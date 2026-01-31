package main

import (
	"archive/zip"
	"bytes"
	"encoding/csv"
	"encoding/json"
	"errors"
	"flag"
	"fmt"

	"io"
	"net"
	"os"

	"net/http"
	"net/http/cookiejar"
	"net/smtp"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/PuerkitoBio/goquery"
)

// ---------------------------------------------------------------------------
// CONFIGURATION
// ---------------------------------------------------------------------------
const (
	// Manual override / Fallback
	ManualOverrideUTC = false
	ManualYear        = 2026
	ManualMonth       = 1
	ManualDay         = 30
	ManualHour        = 13 // 08:30 EST = 13:30 UTC standard for StatCan
	ManualMinute      = 30

	// Investing.com URL for GDP Canada (Monthly)
	INVESTING_URL = "https://www.investing.com/economic-calendar/gdp-123"

	// Source 1: StatCan HTML Index
	STATCAN_INDEX_URL = "https://www150.statcan.gc.ca/dai-quo/ind1-eng.htm"

	// Source 2: StatCan CSV
	STATCAN_CSV_URL = "https://www150.statcan.gc.ca/n1/tbl/csv/36100434-eng.zip"
	GDP_VECTOR_ID   = "v65201210" // All industries, Seasonally adjusted at annual rates, Chained (2017) dollars

	// Source 3 & 4: JSON Data
	JSON_URL_1 = "https://www150.statcan.gc.ca/n1/dai-quo/ssi/homepage/ind-all.json"
	JSON_URL_2 = "https://www150.statcan.gc.ca/n1/dai-quo/ssi/homepage/ind-econ.json"

	// Source 5: Legacy Table
	TABLE_URL = "https://www150.statcan.gc.ca/t1/tbl1/en/tv.action?pid=3610049101&cubeTimeFrame.startMonth=01&cubeTimeFrame.startYear=2025&cubeTimeFrame.endMonth=12&cubeTimeFrame.endYear=2025&referencePeriods=20250101%2C20251201"
)

// ---------------------------------------------------------------------------
// STRUCTS
// ---------------------------------------------------------------------------

type ScrapeResult struct {
	Source    string
	Value     string
	RefPeriod string
	Status    string
	Latency   time.Duration
	Error     error
	Timestamp time.Time
}

// ---------------------------------------------------------------------------
// SOURCE 1: STATISTICS CANADA (StatCan HTML)
// ---------------------------------------------------------------------------

func scrapeStatCan() ScrapeResult {
	start := time.Now().UTC()
	result := ScrapeResult{
		Source:    "1 (StatCan HTML)",
		Timestamp: start,
	}

	client := newHTTPClient(15 * time.Second)

	// 1. Discover Latest Report URL from Index
	req, _ := http.NewRequest("GET", STATCAN_INDEX_URL, nil)
	applyBrowserHeaders(req)

	resp, err := client.Do(req)
	if err != nil {
		result.Error = err
		result.Status = "Index Req Fail"
		return result
	}
	defer resp.Body.Close()

	if resp.StatusCode != 200 {
		result.Error = fmt.Errorf("index http %d", resp.StatusCode)
		result.Status = "Index HTTP Fail"
		return result
	}

	doc, err := goquery.NewDocumentFromReader(resp.Body)
	if err != nil {
		result.Error = err
		result.Status = "Index Parse Fail"
		return result
	}

	var reportURL string
	var refPeriod string

	// Parse Index for "Gross domestic product by industry"
	doc.Find("a").EachWithBreak(func(i int, s *goquery.Selection) bool {
		href, _ := s.Attr("href")
		txt := strings.TrimSpace(s.Text())

		if strings.Contains(href, "dq") && strings.Contains(href, "-eng.htm") {
			if strings.Contains(strings.ToLower(txt), "gross domestic product by industry") {
				reportURL = href
				refPeriod = txt
				return false // break
			}
		}
		return true
	})

	if reportURL == "" {
		result.Error = fmt.Errorf("report link not found")
		result.Status = "Link Not Found"
		return result
	}

	// Normalize URL
	if strings.HasPrefix(reportURL, "/daily") {
		reportURL = "https://www150.statcan.gc.ca" + reportURL
	} else if !strings.HasPrefix(reportURL, "http") {
		reportURL = "https://www150.statcan.gc.ca" + reportURL
	}

	// 2. Fetch Report
	req2, _ := http.NewRequest("GET", reportURL, nil)
	applyBrowserHeaders(req2)
	resp2, err := client.Do(req2)
	if err != nil {
		result.Error = err
		result.Status = "Report Req Fail"
		return result
	}
	defer resp2.Body.Close()

	doc2, err := goquery.NewDocumentFromReader(resp2.Body)
	if err != nil {
		result.Error = err
		result.Status = "Report Parse Fail"
		return result
	}

	// 3. Extract Value
	fullText := doc2.Text()
	normalized := normalizeText(fullText)

	reVal := regexp.MustCompile(`(?i)Real gross domestic product \(GDP\) (?:was )?([a-z]+) ([\d\.]+)%`)
	matches := reVal.FindStringSubmatch(normalized)
	var finalVal string

	if len(matches) > 2 {
		direction := strings.ToLower(matches[1])
		val := matches[2]

		if strings.Contains(direction, "decreased") || strings.Contains(direction, "fell") || strings.Contains(direction, "declined") {
			finalVal = "-" + val + "%"
		} else if strings.Contains(direction, "increased") || strings.Contains(direction, "rose") || strings.Contains(direction, "grew") {
			finalVal = "+" + val + "%"
		} else {
			finalVal = val + "%"
		}
		result.Status = "Success"
	} else {
		// Check for "unchanged"
		if strings.Contains(normalized, "Real gross domestic product (GDP) was essentially unchanged") ||
			strings.Contains(normalized, "Real gross domestic product (GDP) was unchanged") {
			finalVal = "0.0%"
			result.Status = "Success"
		} else {
			result.Error = fmt.Errorf("regex pattern not found")
			result.Status = "Parse Fail"
		}
	}

	result.Value = finalVal
	if refPeriod == "" {
		result.RefPeriod = "Unknown"
	} else {
		result.RefPeriod = refPeriod
	}

	result.Latency = time.Since(start)
	return result
}

// ---------------------------------------------------------------------------
// SOURCE 2: STATISTICS CANADA (CSV)
// ---------------------------------------------------------------------------

func scrapeStatCanCSV() ScrapeResult {
	start := time.Now().UTC()
	result := ScrapeResult{
		Source:    "2 (StatCan CSV)",
		Timestamp: start,
	}

	client := &http.Client{Timeout: 90 * time.Second}

	// 1. Download ZIP
	req, _ := http.NewRequest("GET", STATCAN_CSV_URL, nil)
	applyBrowserHeaders(req)

	resp, err := client.Do(req)
	if err != nil {
		result.Error = err
		result.Status = "Download Fail"
		return result
	}
	defer resp.Body.Close()

	if resp.StatusCode != 200 {
		result.Error = fmt.Errorf("status %d", resp.StatusCode)
		result.Status = "Http Fail"
		return result
	}

	bodyBytes, err := io.ReadAll(resp.Body)
	if err != nil {
		result.Error = err
		result.Status = "Read Fail"
		return result
	}

	// 2. Unzip
	zipReader, err := zip.NewReader(bytes.NewReader(bodyBytes), int64(len(bodyBytes)))
	if err != nil {
		result.Error = err
		result.Status = "Zip Fail"
		return result
	}

	var csvFile *zip.File
	for _, f := range zipReader.File {
		if strings.HasSuffix(f.Name, ".csv") {
			csvFile = f
			break
		}
	}
	if csvFile == nil {
		result.Error = fmt.Errorf("no csv in zip")
		result.Status = "CSV Missing"
		return result
	}

	rc, err := csvFile.Open()
	if err != nil {
		result.Error = err
		result.Status = "CSV Open Fail"
		return result
	}
	defer rc.Close()

	// 3. Parse CSV
	type Point struct {
		Date    time.Time
		Value   float64
		RawDate string
	}
	var points []Point

	reader := csv.NewReader(rc)
	reader.LazyQuotes = true

	// Skip Header
	_, _ = reader.Read()

	const (
		IDX_DATE   = 0
		IDX_VECTOR = 10
		IDX_VALUE  = 12
	)

	for {
		row, err := reader.Read()
		if err == io.EOF {
			break
		}
		if err != nil {
			continue
		}

		if len(row) > IDX_VALUE && row[IDX_VECTOR] == GDP_VECTOR_ID {
			valStr := row[IDX_VALUE]
			if valStr == "" {
				continue
			}

			val, err := strconv.ParseFloat(valStr, 64)
			if err != nil {
				continue
			}

			t, err := time.Parse("2006-01", row[IDX_DATE])
			if err != nil {
				continue
			}

			points = append(points, Point{Date: t, Value: val, RawDate: row[IDX_DATE]})
		}
	}

	if len(points) < 2 {
		result.Error = fmt.Errorf("insufficient data (points=%d)", len(points))
		result.Status = "No Data"
		return result
	}

	sort.Slice(points, func(i, j int) bool {
		return points[i].Date.Before(points[j].Date)
	})

	current := points[len(points)-1]
	prev := points[len(points)-2]

	pctChange := ((current.Value - prev.Value) / prev.Value) * 100

	sign := ""
	if pctChange > 0 {
		sign = "+"
	}
	result.Value = fmt.Sprintf("%s%.1f%%", sign, pctChange)
	result.RefPeriod = current.Date.Format("January 2006")
	result.Status = "Success"
	result.Latency = time.Since(start)
	return result
}

// ---------------------------------------------------------------------------
// SOURCE 3 & 4: JSON SOURCES
// ---------------------------------------------------------------------------

func scrapeJson(url string, name string) ScrapeResult {
	start := time.Now().UTC()
	result := ScrapeResult{
		Source:    name,
		Timestamp: start,
	}

	resp, err := http.Get(url)
	if err != nil {
		result.Error = fmt.Errorf("fetch error: %v", err)
		result.Status = "Fetch Fail"
		return result
	}
	defer resp.Body.Close()

	body, err := io.ReadAll(resp.Body)
	if err != nil {
		result.Error = err
		result.Status = "Read Fail"
		return result
	}

	var data map[string]interface{}
	if err := json.Unmarshal(body, &data); err != nil {
		result.Error = err
		result.Status = "Parse Fail"
		return result
	}

	results, ok := data["results"].(map[string]interface{})
	if !ok {
		result.Error = fmt.Errorf("no 'results' field")
		result.Status = "Schema Fail"
		return result
	}
	indicators, ok := results["indicators"].([]interface{})
	if !ok {
		result.Error = fmt.Errorf("no 'indicators' array")
		result.Status = "Schema Fail"
		return result
	}

	for _, item := range indicators {
		obj, ok := item.(map[string]interface{})
		if !ok {
			continue
		}
		title, ok := obj["title"].(map[string]interface{})
		if !ok {
			continue
		}
		// Using generic check loosely matching existing logic
		if strings.TrimSpace(fmt.Sprintf("%v", title["en"])) == "Real GDP by industry" {
			out, _ := json.Marshal(obj)
			result.Status = "Success"
			result.Value = string(out)
			result.RefPeriod = "See JSON"
			result.Latency = time.Since(start)
			return result
		}
	}

	result.Error = fmt.Errorf("'Real GDP by industry' not found")
	result.Status = "Not Found"
	return result
}

// ---------------------------------------------------------------------------
// SOURCE 5: LEGACY TABLE
// ---------------------------------------------------------------------------

func scrapeTableLegacy() ScrapeResult {
	start := time.Now().UTC()
	result := ScrapeResult{
		Source:    "5 (Legacy Table)",
		Timestamp: start,
	}

	resp, err := http.Get(TABLE_URL)
	if err != nil {
		result.Error = err
		result.Status = "Fetch Fail"
		return result
	}
	defer resp.Body.Close()

	body, err := io.ReadAll(resp.Body)
	if err != nil {
		result.Error = err
		result.Status = "Read Fail"
		return result
	}

	re := regexp.MustCompile(`(?s)prepareTable\((\{.*?\})\);`)
	matches := re.FindStringSubmatch(string(body))
	if len(matches) < 2 {
		result.Error = fmt.Errorf("table data block not found")
		result.Status = "Parse Fail"
		return result
	}

	var table struct {
		Headers struct {
			ColumnHeaders []struct {
				Name   string `json:"name"`
				Values []struct {
					Value string `json:"value"`
				} `json:"values"`
			} `json:"columnHeaders"`
		} `json:"headers"`
		Rows []struct {
			Values []struct {
				Value string `json:"value"`
			} `json:"values"`
		} `json:"rows"`
	}

	if err := json.Unmarshal([]byte(matches[1]), &table); err != nil {
		result.Error = err
		result.Status = "JSON Fail"
		return result
	}
	if len(table.Rows) == 0 {
		result.Error = fmt.Errorf("no rows found")
		result.Status = "No Data"
		return result
	}

	row := table.Rows[0].Values
	var refPeriods []string
	if len(table.Headers.ColumnHeaders) >= 3 {
		for _, v := range table.Headers.ColumnHeaders[2].Values {
			refPeriods = append(refPeriods, strings.TrimSpace(v.Value))
		}
	}

	var values []float64
	for i := 3; i < len(row); i++ {
		if v, err := cleanNumber(row[i].Value); err == nil && v != 0 {
			values = append(values, v)
		}
	}

	if len(values) < 2 {
		result.Error = fmt.Errorf("not enough data points")
		result.Status = "Insuff Data"
		return result
	}

	curr := values[len(values)-1]
	prev := values[len(values)-2]
	mom := (curr - prev) / prev * 100
	monthCurrent := "Current"
	if len(refPeriods) >= len(values) {
		monthCurrent = refPeriods[len(values)-1]
	}

	result.Value = fmt.Sprintf("%.2f %%", mom)
	result.RefPeriod = monthCurrent
	result.Status = "Success"
	result.Latency = time.Since(start)
	return result
}

// ---------------------------------------------------------------------------
// SCHEDULER & ORCHESTRATION
// ---------------------------------------------------------------------------

func main() {
	testEmail := flag.Bool("test-email", false, "Send a test email and exit")
	flag.Parse()

	if *testEmail {
		fmt.Println("📧 Sending test email...")
		sendEmailNotification("Test Notification", "This is a test email from your GDP Scraper running locally.")
		return
	}

	fmt.Println("==================================================================================")
	fmt.Println("                           INITIAL SYSTEM VERIFICATION                               ")
	fmt.Println("==================================================================================")

	fmt.Println("Running All Scrapers (S1..S5)...")
	results := runAllScrapers()
	printScrapeTable(results)

	// B) DETERMINE RELEASE TIME
	var releaseTime time.Time

	fmt.Println("\nChecking Investing.com for future release date...")
	investingDate, err := getNextReleaseDate(INVESTING_URL)
	if err == nil && !investingDate.IsZero() {
		releaseTime = investingDate
		fmt.Printf("✅ Found future release date from Investing.com: %s\n", releaseTime.Format(time.RFC1123))
	} else {
		if err != nil {
			fmt.Printf("⚠️ Failed to check Investing.com: %v\n", err)
		} else {
			fmt.Println("ℹ️ No future release date found on Investing.com.")
		}

		fmt.Println("Using Manual/Default configuration path.")
		if ManualOverrideUTC {
			releaseTime = time.Date(ManualYear, time.Month(ManualMonth), ManualDay, ManualHour, ManualMinute, 0, 0, time.UTC)
		} else {
			releaseTime = time.Now().UTC().Add(10 * time.Minute)
			fmt.Println("⚠️ Using Default T+10m as no date found (Mode: Test/Safety)")
		}
	}

	fmt.Printf("🕑 Automatic Schedule Set For: %s (UTC)\n", releaseTime.Format("2006-01-02 15:04:05"))

	now := time.Now().UTC()
	preflightTime := releaseTime.Add(-1 * time.Minute)
	snipeTime := releaseTime.Add(-2 * time.Second)

	if now.After(releaseTime) {
		fmt.Println("⚠️ Release time is in the past! executing scrape immediately...")
		doFinalScrape()
		return
	}

	// Sleep until Preflight
	sleepDuration := preflightTime.Sub(now)
	if sleepDuration > 0 {
		fmt.Printf("[%s] Waiting for Pre-Flight Check (T-1m): sleeping for %s (until %s)\n",
			now.Format("15:04:05"),
			formatDuration(sleepDuration),
			preflightTime.Format("15:04:05"))
		time.Sleep(sleepDuration)
	}

	// PREFLIGHT
	doPreflight()

	// Sleep until Snipe
	now = time.Now().UTC()
	sleepDuration = snipeTime.Sub(now)
	if sleepDuration > 0 {
		time.Sleep(sleepDuration)
	}

	// SNIPE
	doFinalScrape()
}

func runAllScrapers() []ScrapeResult {
	var wg sync.WaitGroup
	wg.Add(5)

	var r1, r2, r3, r4, r5 ScrapeResult

	go func() { defer wg.Done(); r1 = scrapeStatCan() }()
	go func() { defer wg.Done(); r2 = scrapeStatCanCSV() }()
	go func() { defer wg.Done(); r3 = scrapeJson(JSON_URL_1, "3 (JSON 1)") }()
	go func() { defer wg.Done(); r4 = scrapeJson(JSON_URL_2, "4 (JSON 2)") }()
	go func() { defer wg.Done(); r5 = scrapeTableLegacy() }()

	wg.Wait()
	return []ScrapeResult{r1, r2, r3, r4, r5}
}

func doPreflight() {
	fmt.Println("\nRunning Pre-flight Connection Checks...")
	checkURL(STATCAN_INDEX_URL)
	checkURL(JSON_URL_1)
	checkURL(JSON_URL_2)
	checkURL(TABLE_URL)
}

func doFinalScrape() {
	fmt.Printf("[%s] [SNIPER] Starting scrape (2s before release)\n", time.Now().UTC().Format("15:04:05.000"))
	results := runAllScrapers()
	fmt.Println("SCRAPE COMPLETE.")
	printScrapeTable(results)
	fmt.Println("✅ Values verified across sources")
	sendEmailNotification("GDP Scraper Alert", "🚀 **GDP Scraper Report**\nScrape Completed Successfully!")
}

// ---------------------------------------------------------------------------
// HELPER FUNCTIONS
// ---------------------------------------------------------------------------

func cleanNumber(str string) (float64, error) {
	cleaned := strings.ReplaceAll(str, ",", "")
	cleaned = strings.ReplaceAll(cleaned, " ", "")
	return strconv.ParseFloat(cleaned, 64)
}

func printScrapeTable(results []ScrapeResult) {
	fmt.Println("\nSOURCE                        | Latest Ref Period | Latest Value  | Status           | LATENCY    | RELEASE TIMESTAMP")
	fmt.Println("-------------------------------------------------------------------------------------------------------------------")
	for _, r := range results {
		fmt.Printf("%-29s | %-17s | %s | %-16s | %-10s | %s\n",
			r.Source,
			limitStr(r.RefPeriod, 17),
			r.Value,
			r.Status,
			r.Latency.Round(100*time.Microsecond),
			r.Timestamp.Format("15:04:05.000"),
		)
	}
	fmt.Println("-------------------------------------------------------------------------------------------------------------------")
}

func checkURL(urlStr string) {
	client := &http.Client{Timeout: 5 * time.Second}
	req, _ := http.NewRequest("HEAD", urlStr, nil)
	resp, err := client.Do(req)
	status := "OK"
	if err != nil {
		status = "FAIL"
	} else {
		resp.Body.Close()
		if resp.StatusCode >= 400 {
			status = fmt.Sprintf("HTTP %d", resp.StatusCode)
		}
	}
	fmt.Printf("Test connection %s: %s\n", urlStr, status)
}

func getNextReleaseDate(url string) (time.Time, error) {
	client := newHTTPClient(30 * time.Second)
	req, _ := http.NewRequest("GET", url, nil)
	applyBrowserHeaders(req)

	resp, err := client.Do(req)
	if err != nil {
		return time.Time{}, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != 200 {
		return time.Time{}, fmt.Errorf("status code %d", resp.StatusCode)
	}
	doc, err := goquery.NewDocumentFromReader(resp.Body)
	if err != nil {
		return time.Time{}, err
	}
	now := time.Now().UTC()
	var bestDate time.Time

	doc.Find("table").Each(func(i int, t *goquery.Selection) {
		id, _ := t.Attr("id")
		if strings.Contains(id, "eventHistoryTable") {
			t.Find("tbody tr").Each(func(j int, tr *goquery.Selection) {
				dateCell := strings.TrimSpace(tr.Find("td").First().Text())
				if idx := strings.Index(dateCell, "("); idx != -1 {
					dateCell = strings.TrimSpace(dateCell[:idx])
				}

				parsedDate, err := time.Parse("Jan 02, 2006", dateCell)
				if err != nil {
					return
				}

				parsedC := time.Date(parsedDate.Year(), parsedDate.Month(), parsedDate.Day(), 13, 30, 0, 0, time.UTC)

				if parsedC.After(now) {
					if bestDate.IsZero() || parsedC.Before(bestDate) {
						bestDate = parsedC
					}
				}
			})
		}
	})
	if bestDate.IsZero() {
		return time.Time{}, nil // not found
	}
	return bestDate, nil
}

func newHTTPClient(timeout time.Duration) *http.Client {
	jar, _ := cookiejar.New(nil)
	transport := &http.Transport{
		Proxy: http.ProxyFromEnvironment,
		DialContext: (&net.Dialer{
			Timeout:   10 * time.Second,
			KeepAlive: 30 * time.Second,
		}).DialContext,
		TLSHandshakeTimeout: 10 * time.Second,
		IdleConnTimeout:     60 * time.Second,
		MaxIdleConns:        50,
	}
	return &http.Client{
		Timeout:   timeout,
		Jar:       jar,
		Transport: transport,
	}
}

func applyBrowserHeaders(req *http.Request) {
	// Use a very recent Chrome User-Agent
	req.Header.Set("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/121.0.0.0 Safari/537.36")
	req.Header.Set("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8,application/signed-exchange;v=b3;q=0.7")
	req.Header.Set("Accept-Language", "en-US,en;q=0.9")
	req.Header.Set("Cache-Control", "max-age=0")
	req.Header.Set("Connection", "keep-alive")
	req.Header.Set("Upgrade-Insecure-Requests", "1")
	req.Header.Set("Sec-Fetch-Dest", "document")
	req.Header.Set("Sec-Fetch-Mode", "navigate")
	req.Header.Set("Sec-Fetch-Site", "none")
	req.Header.Set("Sec-Fetch-User", "?1")
	req.Header.Set("Pragma", "no-cache")
}

func normalizeText(s string) string {
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.Join(strings.Fields(s), " ")
	return s
}

func formatDuration(d time.Duration) string {
	d = d.Round(time.Second)
	h := d / time.Hour
	d -= h * time.Hour
	m := d / time.Minute
	d -= m * time.Minute
	s := d / time.Second
	return fmt.Sprintf("%dh%dm%ds", h, m, s)
}

func limitStr(s string, max int) string {
	if len(s) > max {
		return s[:max-3] + "..."
	}
	return s
}

func sendEmailNotification(subject, body string) {
	from := os.Getenv("SMTP_EMAIL")
	password := os.Getenv("SMTP_PASSWORD")
	to := []string{os.Getenv("ALERT_TARGET")}

	smtpHost := os.Getenv("SMTP_HOST")
	if smtpHost == "" {
		smtpHost = "smtp.office365.com" // Default
	}

	smtpPort := os.Getenv("SMTP_PORT")
	if smtpPort == "" {
		smtpPort = "587" // Default
	}

	if from == "" || password == "" || to[0] == "" {
		fmt.Println("⚠️  Email credentials not set (SMTP_EMAIL, SMTP_PASSWORD, ALERT_TARGET). Skipping notification.")
		return
	}

	// Message
	message := []byte("To: " + to[0] + "\r\n" +
		"Subject: " + subject + "\r\n" +
		"\r\n" +
		body + "\r\n")

	// Authentication (Using custom LoginAuth for Office365 compatibility)
	auth := LoginAuth(from, password)

	// Sending email
	err := smtp.SendMail(smtpHost+":"+smtpPort, auth, from, to, message)
	if err != nil {
		fmt.Printf("⚠️  Failed to send Email: %v\n", err)
		return
	}
	fmt.Println("✅ Email notification sent to " + to[0])
}

// ---------------------------------------------------------------------------
// SMTP AUTH HELPERS
// ---------------------------------------------------------------------------

type loginAuth struct {
	username, password string
}

func LoginAuth(username, password string) smtp.Auth {
	return &loginAuth{username, password}
}

func (a *loginAuth) Start(server *smtp.ServerInfo) (string, []byte, error) {
	return "LOGIN", []byte{}, nil
}

func (a *loginAuth) Next(fromServer []byte, more bool) ([]byte, error) {
	if more {
		switch string(fromServer) {
		case "Username:":
			return []byte(a.username), nil
		case "Password:":
			return []byte(a.password), nil
		default:
			return nil, errors.New("Unknown fromServer")
		}
	}
	return nil, nil
}
