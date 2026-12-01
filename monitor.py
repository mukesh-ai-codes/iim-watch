"""theIPMlabs official-update watcher.

Checks every page in urls.txt, finds NEW links/notices since the last run,
and alerts via Telegram / Email / WhatsApp (whichever secrets are set).

Deep watch:
  * exact pages (anything that is not a bare homepage) are also watched for
    wording/date changes in their text;
  * important PDFs linked from those pages (current cycle, or brochure / dates /
    notice / admission / fee / prospectus ...) are downloaded every run, and the
    alert lists the lines that changed inside the PDF.
State is kept in state.json and pdfs.json (committed back by the workflow).
"""
import hashlib
import io
import json
import os
import re
import smtplib
import sys
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, wait
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText

import requests
import urllib3
from bs4 import BeautifulSoup

try:  # browser-like fetcher: gets past many "403 Forbidden" bot blocks
    from curl_cffi import requests as cffi_requests
except Exception:  # noqa: BLE001
    cffi_requests = None

try:  # reads the text inside PDFs so alerts can show what changed
    from pypdf import PdfReader
except Exception:  # noqa: BLE001
    PdfReader = None

urllib3.disable_warnings()

BASE = os.path.dirname(os.path.abspath(__file__))
URLS_FILE = os.path.join(BASE, "urls.txt")
STATE_FILE = os.path.join(BASE, "state.json")
PDF_FILE = os.path.join(BASE, "pdfs.json")

FAIL_ALERT_AFTER = 4        # consecutive failed checks before a "site down" alert
DOWN_ALERT_GAP_HOURS = 24   # a flaky site sends at most one "not reachable" (+ "back online") per day
TIME_BUDGET = 6 * 60       # seconds; slow sites past this count as "failed" so the run still finishes
BIG_CHANGE = 30             # more new links than this = probably a redesign
MAX_LINKS_PER_SITE = 12     # cap links listed per site in one alert
MAX_TEXT_LINES = 8          # cap changed text lines listed per page in one alert
BIG_TEXT_CHANGE = 40        # more new lines than this = probably a redesign
SEEN_CAP = 1500             # remembered text lines per page (stops rotating text re-alerting)
MAX_PDFS = 80               # most PDFs downloaded per run
PDF_MAX_BYTES = 25 * 1024 * 1024
PDF_MAX_PAGES = 80          # pages of each PDF read for text
PDF_FORGET_DAYS = 14        # stop tracking a PDF no page has linked to for this long
PDF_DROP_AFTER = 96         # stop tracking a PDF after this many failed downloads in a row (~1 day)
HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"),
    "Accept-Language": "en-IN,en;q=0.9",
}
SKIP_SCHEMES = ("javascript:", "mailto:", "tel:", "whatsapp:", "#")


# ---------------------------------------------------------------- helpers
def load_urls():
    sites = []
    with open(URLS_FILE, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or "|" not in line:
                continue
            parts = [p.strip() for p in line.split("|")]
            name, url = parts[0], parts[1]
            # optional 3rd field: "text" = always watch wording/dates, "links" = links only.
            # Left blank: exact pages get text watching, bare homepages get links only.
            mode = parts[2].lower() if len(parts) > 2 else ""
            if mode not in ("text", "links"):
                mode = "links" if is_homepage(url) else "text"
            sites.append((name, url, mode))
    return sites


def is_homepage(url):
    p = urllib.parse.urlsplit(url)
    return p.path in ("", "/") and not p.query


def load_state():
    if os.path.exists(STATE_FILE):
        with open(STATE_FILE, encoding="utf-8") as f:
            return json.load(f)
    return {}


GENERIC_TEXT = re.compile(r"^(view|download|click|read|more|here|link|details|know|pdf|open|notice)\b", re.I)


def label(u, t):
    """Make vague link text ("View Dates", "Download") useful by adding the file name."""
    fname = urllib.parse.unquote(u.rstrip("/").rsplit("/", 1)[-1])
    if fname and fname not in t and (len(t) < 25 or GENERIC_TEXT.match(t)):
        return f"{t} — {fname}"
    return t


def ist_now():
    return (datetime.now(timezone.utc) + timedelta(hours=5, minutes=30)).strftime("%d %b, %I:%M %p IST")


def save_state(state):
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, indent=1, ensure_ascii=False, sort_keys=True)


def clean(text):
    return re.sub(r"\s+", " ", text or "").strip()


OFFICIAL_SUFFIXES = (".ac.in", ".edu.in", ".nic.in", ".gov.in", ".edu")


def site_key(host):
    """Registered domain, e.g. www.iimidr.ac.in -> iimidr.ac.in, exams.nta.nic.in -> nta.nic.in."""
    parts = host.lower().split(":")[0].split(".")
    if len(parts) >= 3 and parts[-2] in ("ac", "edu", "nic", "gov", "co", "org", "res"):
        return ".".join(parts[-3:])
    return ".".join(parts[-2:])


def is_relevant(page_url, link_url):
    """Keep only links on the same website (blocks injected spam / ads / social links).
    Also keep PDFs/docs hosted on other official Indian education/government sites."""
    a = urllib.parse.urlsplit(page_url).netloc
    b = urllib.parse.urlsplit(link_url).netloc
    if site_key(a) == site_key(b):
        return True
    path = urllib.parse.urlsplit(link_url).path.lower()
    return path.endswith((".pdf", ".doc", ".docx")) and b.lower().endswith(OFFICIAL_SUFFIXES)


def norm_url(base, href):
    href = href.strip()
    if not href or href.lower().startswith(SKIP_SCHEMES):
        return None
    full = urllib.parse.urljoin(base, href)
    p = urllib.parse.urlsplit(full)
    if p.scheme not in ("http", "https"):
        return None
    # drop fragments and common cache-buster / session params
    q = [(k, v) for k, v in urllib.parse.parse_qsl(p.query)
         if k.lower() not in ("v", "ver", "_", "t", "ts", "sid", "phpsessid", "utm_source",
                              "utm_medium", "utm_campaign")]
    return urllib.parse.urlunsplit((p.scheme, p.netloc.lower(), p.path, urllib.parse.urlencode(q), ""))


def fetch(url):
    """Try a real-browser fingerprint first, then plain requests."""
    errors = []
    tries = []
    if cffi_requests is not None:
        tries.append(lambda: cffi_requests.get(url, impersonate="chrome", timeout=45,
                                               verify=False, allow_redirects=True))
    tries.append(lambda: requests.get(url, headers=HEADERS, timeout=45, verify=False))
    for attempt in range(2):
        for get in tries:
            try:
                r = get()
                r.raise_for_status()
                return r
            except Exception as e:  # noqa: BLE001
                errors.append(e)
        time.sleep(3)
    first = errors[0]
    raise RuntimeError(str(first)[:150] + (" [browser mode]" if cffi_requests else " [basic mode]"))


# lines that change on their own (site-wide stamps) — never alert on these
NOISE_LINE = re.compile(r"last\s*updated|last\s*modified|visitor|hit\s*count|copyright|©|"
                        r"all rights reserved|\b(days?|hours?|hrs?|mins?|minutes?|seconds?)\s*(left|ago|to go)\b|"
                        r"countdown|today is|current time|page\s*views?", re.I)


def parse_html(html, base_url, page_url):
    """Return (links, text_hash, text_lines) from an HTML string."""
    soup = BeautifulSoup(html, "html.parser")
    for tag in soup(["script", "style", "noscript"]):
        tag.decompose()
    links = {}
    for a in soup.find_all("a", href=True):
        u = norm_url(base_url, a["href"])
        if not u or not is_relevant(page_url, u):
            continue
        text = clean(a.get_text(" ")) or clean(a.get("title")) or u.rsplit("/", 1)[-1]
        if u not in links or len(text) > len(links[u]):
            links[u] = text[:200]
    return links, text_hash(soup.get_text(" ")), text_lines(soup.get_text("\n"))


def text_lines(raw):
    """Visible text, line by line (for "text" mode pages such as key-dates tables)."""
    lines, seen = [], set()
    for ln in raw.split("\n"):
        ln = clean(ln)[:300]
        if ln and ln not in seen and not NOISE_LINE.search(ln):
            seen.add(ln)
            lines.append(ln)
    return lines


def text_hash(raw):
    # numbers stripped so counters/clocks don't trigger
    return hashlib.sha256(re.sub(r"\d+", "", clean(raw)).encode()).hexdigest()


MD_LINK = re.compile(r"\[([^\]]*)\]\((https?://[^)\s]+)\)")


def via_wordpress(url):
    """WordPress sites: read the page through the site's own public JSON API."""
    p = urllib.parse.urlsplit(url)
    slug = [x for x in p.path.split("/") if x]
    if not slug:
        return None
    api = f"{p.scheme}://{p.netloc}/wp-json/wp/v2/pages?slug={slug[-1]}&_fields=content,link"
    r = requests.get(api, headers=HEADERS, timeout=45, verify=False)
    r.raise_for_status()
    data = r.json()
    if not data:
        return None
    return parse_html(data[0]["content"]["rendered"], url, url)


def via_reader(url):
    """Last resort: a free page-reader service that opens the page like a real browser."""
    r = requests.get("https://r.jina.ai/" + url, headers={"Accept": "text/plain"}, timeout=60)
    r.raise_for_status()
    md = r.text
    links = {}
    for text, href in MD_LINK.findall(md):
        u = norm_url(url, href)
        if u and is_relevant(url, u):
            t = clean(re.sub(r"[!*_#>`]|\[|\]", " ", text)) or u.rsplit("/", 1)[-1]
            if u not in links or len(t) > len(links[u]):
                links[u] = t[:200]
    plain = MD_LINK.sub(lambda m: m.group(1), md)
    body = plain.split("Markdown Content:", 1)[-1]
    return links, text_hash(body), text_lines(body)


def snapshot(url):
    """Return (links, text_hash, text_lines, via) for a page.
    If the normal fetch shows no links (site blocking bots / JS-only page),
    try other routes before giving up — and never report a blank page as OK."""
    r = fetch(url)
    ctype = r.headers.get("Content-Type", "")
    if "html" not in ctype and not r.text.lstrip().startswith("<"):
        return {}, hashlib.sha256(r.content).hexdigest(), [], "file"
    links, h, lines = parse_html(r.text, r.url, url)
    if links:
        return links, h, lines, "direct"
    title = clean(BeautifulSoup(r.text, "html.parser").title.get_text()
                  if BeautifulSoup(r.text, "html.parser").title else "")[:60]
    for label, route in (("wordpress", via_wordpress), ("reader", via_reader)):
        try:
            got = route(url)
            if got and got[0]:
                return got[0], got[1], got[2], label
        except Exception as e:  # noqa: BLE001
            print(f"  {label} route failed for {url}: {str(e)[:100]}")
    raise RuntimeError(f"BLOCKED - page opens but shows no links (title: '{title or 'none'}')")


def check(site):
    name, url, mode = site
    try:
        links, h, lines, via = snapshot(url)
        return name, url, mode, links, h, lines, via, None
    except Exception as e:  # noqa: BLE001
        return name, url, mode, None, None, None, None, f"{type(e).__name__}: {str(e)[:120]}"


# ---------------------------------------------------------------- deep watch: PDFs
PDF_CURRENT = re.compile(r"(?<!\d)(?:2027|2026[-_ ]?(?:20)?27|26[-_]27)(?!\d)")
PDF_OLD = re.compile(r"(?<!\d)20(?:0\d|1\d|2[0-6])(?!\d)")
PDF_KEY = re.compile(r"date|schedule|brochure|prospectus|notice|notification|admission|merit|shortlist|"
                     r"result|interview|eligib|fee|bulletin|guideline|instruction|selection|counsel|"
                     r"wait.?list|offer|seat|ipm|ipmat|bba|bms|faq|(?<![a-z])ug(?![a-z])|undergrad", re.I)
PDF_SKIP = re.compile(r"sample|placement|annual.?report|nirf|tender|recruit|job|vacanc|(?<![a-z])rti(?![a-z])|"
                      r"naac|iqac|audit|minutes|newsletter|faculty|phd|fpm|(?<![a-z])mba(?![a-z])|pgp|epgp|"
                      r"exec|water|ragging|data.?pro|research|biodivers|conclave|yearbook|(?<![a-z])act(?![a-z])|"
                      r"rules|degree|certificate|form(?![a-z])|affidavit|affadavit|billdesk|terms|"
                      r"academic.?calendar|coffee|reservation", re.I)


def pdf_kind(u, text):
    """'current' (this cycle), 'keyword' (brochure/dates/fee... with no old year) or None."""
    if ".pdf" not in u.lower():
        return None
    fname = urllib.parse.unquote(urllib.parse.urlsplit(u).path.rsplit("/", 1)[-1])
    words = f"{fname} {text}"
    if PDF_SKIP.search(words):
        return None
    if PDF_CURRENT.search(f"{urllib.parse.unquote(u)} {text}"):
        return "current"
    if PDF_OLD.search(words):
        return None
    return "keyword" if PDF_KEY.search(words) else None


def load_pdfs():
    if os.path.exists(PDF_FILE):
        with open(PDF_FILE, encoding="utf-8") as f:
            return json.load(f)
    return {}


def save_pdfs(pdfs):
    with open(PDF_FILE, "w", encoding="utf-8") as f:
        json.dump(pdfs, f, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def line_id(ln):
    return hashlib.sha1(ln.encode()).hexdigest()[:10]


def pdf_lines(data):
    """Text lines inside a PDF (empty list if it can't be read, e.g. a scanned image)."""
    if PdfReader is None:
        return []
    try:
        reader = PdfReader(io.BytesIO(data))
        raw = []
        for page in reader.pages[:PDF_MAX_PAGES]:
            raw.append(page.extract_text() or "")
        return text_lines("\n".join(raw))
    except Exception as e:  # noqa: BLE001
        print("  PDF text read failed:", str(e)[:100])
        return []


def check_pdf(u, rec):
    """Download one tracked PDF. Returns (url, status, info): status is
    'same' (server says unchanged), 'got' (info = (bytes_hash, lines, etag, last_modified)) or 'fail'."""
    hdrs = dict(HEADERS)
    if rec.get("etag"):
        hdrs["If-None-Match"] = rec["etag"]
    if rec.get("lm"):
        hdrs["If-Modified-Since"] = rec["lm"]
    try:
        r = None
        try:
            r = requests.get(u, headers=hdrs, timeout=60, verify=False, stream=True)
            if r.status_code in (401, 403, 406, 429) and cffi_requests is not None:
                r = None
        except Exception:  # noqa: BLE001
            r = None
        if r is None and cffi_requests is not None:
            r = cffi_requests.get(u, impersonate="chrome", timeout=60, verify=False,
                                  allow_redirects=True)
        if r is None:
            raise RuntimeError("no response")
        if r.status_code == 304:
            return u, "same", None
        r.raise_for_status()
        if hasattr(r, "iter_content"):
            buf = io.BytesIO()
            for chunk in r.iter_content(65536):
                buf.write(chunk)
                if buf.tell() > PDF_MAX_BYTES:
                    raise RuntimeError("file too big")
            data = buf.getvalue()
        else:
            data = r.content
        if b"%PDF" not in data[:1024]:
            raise RuntimeError("not a PDF (maybe blocked or moved)")
        etag, lm = r.headers.get("ETag"), r.headers.get("Last-Modified")
        return u, "got", (hashlib.sha256(data).hexdigest(), pdf_lines(data), etag, lm)
    except Exception as e:  # noqa: BLE001
        return u, "fail", f"{type(e).__name__}: {str(e)[:100]}"


def pdf_update(u, rec, status, info):
    """Apply one download result to the PDF's record; return alert text or None."""
    if status == "same":
        rec["fails"] = 0
        return None
    if status == "fail":
        rec["fails"] = rec.get("fails", 0) + 1
        print(f"  PDF failed ({rec['fails']}x): {u} — {info}")
        return None
    rec["fails"] = 0
    h, lines, etag, lm = info
    rec["etag"], rec["lm"] = etag, lm
    old_hash, old_ids = rec.get("hash"), rec.get("lines")
    rec["hash"] = h
    new_ids = [line_id(ln) for ln in lines]
    rec["lines"] = new_ids[:3000] if lines else None
    if old_hash is None or h == old_hash:
        return None  # first look (learn quietly) or identical file
    title = f"📄 {rec.get('page', 'PDF')} — PDF updated: {label(u, rec.get('name') or '')}\n  {u}"
    if not lines:
        return title + "\n  (couldn't read its text — open the PDF to see what changed)"
    if not old_ids:
        return title + "\n  (open the PDF to see what changed)"
    old_set, new_set = set(old_ids), set(new_ids)
    added = [ln for ln, i in zip(lines, new_ids) if i not in old_set]
    gone = sum(1 for i in old_ids if i not in new_set)
    if not added and not gone:
        return None  # same text, file just re-saved
    msg = [title]
    msg += [f"  ➕ {ln}" for ln in added[:10]]
    if len(added) > 10:
        msg.append(f"  …and {len(added) - 10} more new lines")
    if gone:
        msg.append(f"  ➖ {gone} old line(s) removed or changed")
    return "\n".join(msg)


# ---------------------------------------------------------------- notify
def send_telegram(msg):
    tok, chat = os.getenv("TELEGRAM_TOKEN"), os.getenv("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        return
    for i in range(0, len(msg), 3900):
        try:
            requests.post(f"https://api.telegram.org/bot{tok}/sendMessage",
                          data={"chat_id": chat, "text": msg[i:i + 3900],
                                "disable_web_page_preview": "true"}, timeout=30)
        except Exception as e:  # noqa: BLE001
            print("Telegram error:", e)


def send_email(subject, msg):
    user, pwd = os.getenv("EMAIL_USER"), os.getenv("EMAIL_APP_PASSWORD")
    to = os.getenv("EMAIL_TO") or user
    if not user or not pwd:
        return
    try:
        m = MIMEText(msg, "plain", "utf-8")
        m["Subject"], m["From"], m["To"] = subject, user, to
        with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=30) as s:
            s.login(user, pwd)
            s.sendmail(user, [t.strip() for t in to.split(",")], m.as_string())
    except Exception as e:  # noqa: BLE001
        print("Email error:", e)


def send_whatsapp(msg):
    """WhatsApp via GREEN-API (preferred) or CallMeBot (old fallback)."""
    phone = "".join(c for c in (os.getenv("WA_PHONE") or "") if c.isdigit())
    if not phone:
        return
    g_url = (os.getenv("GREEN_API_URL") or "").rstrip("/")
    g_id, g_tok = os.getenv("GREEN_ID_INSTANCE"), os.getenv("GREEN_API_TOKEN")
    if g_url and g_id and g_tok:
        for i in range(0, len(msg), 4000):
            try:
                r = requests.post(f"{g_url}/waInstance{g_id}/sendMessage/{g_tok}",
                                  json={"chatId": f"{phone}@c.us", "message": msg[i:i + 4000]},
                                  timeout=40)
                if r.status_code != 200:
                    print("WhatsApp (GREEN-API) error:", r.status_code, r.text[:200])
                time.sleep(2)
            except Exception as e:  # noqa: BLE001
                print("WhatsApp (GREEN-API) error:", e)
        return
    key = os.getenv("WA_APIKEY")
    if not key:
        return
    for i in range(0, len(msg), 1500):
        try:
            requests.get("https://api.callmebot.com/whatsapp.php",
                         params={"phone": phone, "text": msg[i:i + 1500], "apikey": key},
                         timeout=40)
            time.sleep(2)
        except Exception as e:  # noqa: BLE001
            print("WhatsApp error:", e)


def notify(subject, msg):
    print("=" * 60, "\n" + msg)
    send_telegram(msg)
    send_email(subject, msg)
    send_whatsapp(msg)


# ---------------------------------------------------------------- main
def text_changes(name, url, s, lines, new_link_texts):
    """Compare a page's text with what was seen before; return alert text or None."""
    old_lines = s.get("text")
    seen = s.get("seen")
    if seen is None and old_lines is not None:
        seen = [line_id(ln) for ln in old_lines]
    s["text"] = lines
    if seen is None:  # first look at this page's text: learn quietly
        s["seen"] = [line_id(ln) for ln in lines][-SEEN_CAP:]
        return None
    seen_set = set(seen)
    added = [ln for ln in lines if line_id(ln) not in seen_set]
    seen += [line_id(ln) for ln in added]
    s["seen"] = seen[-SEEN_CAP:]
    # a new notice already listed as a new link doesn't need repeating
    added = [ln for ln in added if ln.lower() not in new_link_texts]
    if not added:
        return None
    if len(added) > BIG_TEXT_CHANGE:
        return f"🔄 {name}: page text changed a lot ({len(added)} new lines — possibly a redesign). Check: {url}"
    new_set = set(lines)
    removed = [ln for ln in (old_lines or []) if ln not in new_set]
    msg = [f"🗓️ {name}: page text changed\n  {url}"]
    msg += [f"  ➕ {ln}" for ln in added[:MAX_TEXT_LINES]]
    msg += [f"  ➖ {ln}" for ln in removed[:MAX_TEXT_LINES]]
    if len(added) > MAX_TEXT_LINES or len(removed) > MAX_TEXT_LINES:
        msg.append("  …more changes — open the page")
    return "\n".join(msg)


def main():
    sites = load_urls()
    state = load_state()
    pdfs = load_pdfs()
    first_run = not state
    now = datetime.now(timezone.utc)
    pool = ThreadPoolExecutor(max_workers=16)
    futs = [(pool.submit(check, site), site) for site in sites]
    pdf_futs = {pool.submit(check_pdf, u, rec): u for u, rec in pdfs.items()}
    done, pending = wait([f for f, _ in futs] + list(pdf_futs), timeout=TIME_BUDGET)
    results = []
    for f, (name, url, mode) in futs:
        if f in done:
            results.append(f.result())
        else:
            results.append((name, url, mode, None, None, None, None,
                            f"Timeout: still loading after {TIME_BUDGET // 60} min"))
    pool.shutdown(wait=False, cancel_futures=True)
    if pending:
        print(f"{len(pending)} page(s)/PDF(s) still loading after {TIME_BUDGET}s — counted as failed this run")

    updates, down, recovered, ok, failed = [], [], [], 0, []
    found_pdfs = {}  # PDF links seen on exact pages this run: url -> (kind, link text, page name)
    for name, url, mode, links, h, lines, via, err in results:
        s = state.setdefault(url, {"name": name, "links": {}, "hash": None, "fails": 0})
        s["name"] = name
        if err:
            s["fails"] = s.get("fails", 0) + 1
            failed.append(f"• {name} — {err}")
            # flaky sites: at most one "not reachable" alert per site per DOWN_ALERT_GAP_HOURS
            last = s.get("down_alert_at")
            quiet = last and (now - datetime.fromisoformat(last)).total_seconds() < DOWN_ALERT_GAP_HOURS * 3600
            if s["fails"] == FAIL_ALERT_AFTER and not quiet:
                down.append(f"• {name}\n  {url}\n  ({err})")
                s["down_alert_at"] = now.isoformat()
                s["down_open"] = True
            continue
        ok += 1
        # "back online" only follows a "not reachable" alert that was actually sent
        if s.get("down_open", s.get("fails", 0) >= FAIL_ALERT_AFTER):
            recovered.append(f"• {name}")
        s["down_open"] = False
        s["fails"] = 0
        if s.get("via") != via:
            # read through a different route than last time: re-learn the page quietly
            if s.get("via") is not None or via != "direct":
                s["hash"] = None
                s.pop("text", None)
                s.pop("seen", None)
            s["via"] = via
        old_links = s.get("links", {})
        new = {u: t for u, t in links.items() if u not in old_links}
        # same link, new wording (e.g. "BMS AT 2025" -> "BMS AT 2027")
        renamed = {u: (old_links[u], t) for u, t in links.items()
                   if u in old_links and t and old_links[u]
                   and t.lower() != old_links[u].lower()}
        learning = s.get("hash") is None or first_run
        if not learning:
            if len(new) + len(renamed) > BIG_CHANGE:
                updates.append(f"🔄 {name}: page changed a lot ({len(new) + len(renamed)} "
                               f"links new/changed — possibly a redesign). Check: {url}")
            elif new or renamed:
                msg_lines = [f"📢 {name}"]
                for u, t in list(new.items())[:MAX_LINKS_PER_SITE]:
                    msg_lines.append(f"  • {label(u, t)}\n    {u}")
                if len(new) > MAX_LINKS_PER_SITE:
                    msg_lines.append(f"  …and {len(new) - MAX_LINKS_PER_SITE} more: {url}")
                for u, (old_t, t) in list(renamed.items())[:MAX_LINKS_PER_SITE]:
                    msg_lines.append(f"  ✏️ {label(u, t)}\n    (was: {old_t})\n    {u}")
                updates.append("\n".join(msg_lines))
            elif h != s.get("hash") and not links:
                updates.append(f"📄 {name}: file/page content changed\n  {url}")
        if mode == "text" and via != "file":
            if learning:
                s.pop("seen", None)
                s.pop("text", None)
            new_texts = {t.lower() for t in new.values()} | {t.lower() for _, t in renamed.values()}
            change = text_changes(name, url, s, lines, new_texts)
            if change:
                updates.append(change)
            for u, t in links.items():
                kind = pdf_kind(u, t)
                twin = u.replace("://www.", "://", 1) if "://www." in u else u.replace("://", "://www.", 1)
                if kind and twin not in found_pdfs and twin not in pdfs:
                    found_pdfs.setdefault(u, (kind, t, name))
        else:
            s.pop("text", None)
            s.pop("seen", None)
        # keep union of links so items that flicker don't re-alert
        merged = dict(old_links)
        merged.update(links)
        s["links"] = merged
        s["hash"] = h

    # forget sites removed from urls.txt
    current = {u for _, u, _ in sites}
    for u in list(state):
        if u not in current:
            old = state.pop(u)
            # a PDF that was listed by hand: hand its saved fingerprint to the PDF watcher
            if old.get("via") == "file" and ".pdf" in u.lower() and u not in pdfs and old.get("hash"):
                pdfs[u] = {"added": now.strftime("%Y-%m-%d"), "hash": old["hash"], "fails": 0,
                           "kind": "current", "name": old.get("name", ""), "page": old.get("name", "PDF"),
                           "seen_on": now.strftime("%Y-%m-%d")}
    save_state(state)

    # ---- deep watch: PDFs
    stamp = now.strftime("%Y-%m-%d")
    for f, u in pdf_futs.items():
        rec = pdfs[u]
        if f in done:
            alert = pdf_update(u, rec, *f.result()[1:])
            if alert and not first_run:
                updates.append(alert)
    for u, (kind, t, page) in found_pdfs.items():
        rec = pdfs.setdefault(u, {"added": stamp, "hash": None, "fails": 0})
        rec.update({"kind": kind, "name": t, "page": page, "seen_on": stamp})
    for u in list(pdfs):  # stop tracking PDFs no page links to any more, or that keep failing
        rec = pdfs[u]
        last = datetime.strptime(rec.get("seen_on", stamp), "%Y-%m-%d").replace(tzinfo=timezone.utc)
        if (now - last).days > PDF_FORGET_DAYS or rec.get("fails", 0) >= PDF_DROP_AFTER:
            del pdfs[u]
    if len(pdfs) > MAX_PDFS:  # keep this cycle's PDFs first, then the newest
        order = sorted(pdfs, key=lambda u: (pdfs[u].get("kind") == "current", pdfs[u].get("added", "")),
                       reverse=True)
        for u in order[MAX_PDFS:]:
            del pdfs[u]
    save_pdfs(pdfs)
    print(f"PDFs tracked: {len(pdfs)}")

    if first_run:
        msg = (f"✅ theIPMlabs watcher is LIVE\n{ok}/{len(sites)} pages reachable.\n"
               "You'll get a message whenever an official page adds something new.")
        if failed:
            msg += "\n\nCould not reach (will keep retrying):\n" + "\n".join(failed)
        notify("theIPMlabs watcher is live", msg)
        return

    parts = []
    if updates:
        parts.append("🚨 NEW OFFICIAL UPDATES\n\n" + "\n\n".join(updates))
    if down:
        parts.append(f"⚠️ Not reachable ({FAIL_ALERT_AFTER} checks in a row):\n" + "\n".join(down))
    if recovered:
        parts.append("✅ Back online:\n" + "\n".join(recovered))
    if parts:
        notify("IPM/IIM official update", "\n\n".join(parts) +
               f"\n\nChecked: {ist_now()}\n(Always open the official link before posting.)")
    else:
        print(f"No changes. {ok}/{len(sites)} reachable.")
        if failed:
            print("\n".join(failed))


if __name__ == "__main__":
    rc = main()
    sys.stdout.flush()
    # don't wait for stuck downloads — state is saved and alerts are sent already
    os._exit(rc or 0)
