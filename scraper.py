#!/usr/bin/env python3
"""
Job scanner  ->  writes jobs.json   (Python standard library only, no installs)

Reads the job feeds listed in FEEDS, opens each new post to pull out
last date / age / qualification / notification link, and saves everything
to jobs.json. The website (index.html) loads jobs.json on every visit.

To scan MORE sources: add a line to FEEDS (any WordPress / Blogger site has
an RSS feed, usually  https://SITE/feed/ ).
"""
import datetime as dt
import hashlib
import html
import json
import re
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from email.utils import parsedate_to_datetime

OUT = "jobs.json"
UA = {"User-Agent": "Mozilla/5.0 (compatible; JobScanner/1.0)"}
TIMEOUT = 20
MAX_DETAIL = 80      # post pages opened per run (rest are done on later runs)
KEEP_EXPIRED_DAYS = 14
KEEP_UNDATED_DAYS = 60

# sector: "Government" or "Private" (default for that source; text can override)
# NOTE: feed addresses are not guaranteed - check the run log (the "sources"
# part of jobs.json) and remove / replace any that show an error.
FEEDS = [
    {"name": "FreeJobAlert", "url": "https://www.freejobalert.com/feed/", "sector": "Government"},
    {"name": "SarkariResult", "url": "https://www.sarkariresult.com/feed/", "sector": "Government"},
    {"name": "RojgarResult", "url": "https://www.rojgarresult.com/feed/", "sector": "Government"},
    {"name": "SarkariNaukriBlog", "url": "https://www.sarkarinaukriblog.com/feeds/posts/default?alt=rss&max-results=100", "sector": "Government"},
    {"name": "FreeJobAlert-Private", "url": "https://www.freejobalert.com/category/private-jobs/feed/", "sector": "Private"},
]

STATES = [
    "Andhra Pradesh", "Arunachal Pradesh", "Assam", "Bihar", "Chhattisgarh", "Goa", "Gujarat",
    "Haryana", "Himachal Pradesh", "Jharkhand", "Karnataka", "Kerala", "Madhya Pradesh",
    "Maharashtra", "Manipur", "Meghalaya", "Mizoram", "Nagaland", "Odisha", "Punjab",
    "Rajasthan", "Sikkim", "Tamil Nadu", "Telangana", "Tripura", "Uttar Pradesh",
    "Uttarakhand", "West Bengal", "Delhi", "Ladakh", "Chandigarh", "Puducherry",
    "Andaman", "Lakshadweep",
]
STATE_ALIASES = {
    "jammu": "Jammu & Kashmir", "kashmir": "Jammu & Kashmir", "orissa": "Odisha",
    "uppsc": "Uttar Pradesh", "upsssc": "Uttar Pradesh", "bpsc": "Bihar", "bssc": "Bihar",
    "mppsc": "Madhya Pradesh", "mpesb": "Madhya Pradesh", "rpsc": "Rajasthan",
    "rssb": "Rajasthan", "hpsc": "Haryana", "hssc": "Haryana", "tnpsc": "Tamil Nadu",
    "tnusrb": "Tamil Nadu", "kpsc": "Karnataka", "wbpsc": "West Bengal", "wbssc": "West Bengal",
    "ossc": "Odisha", "opsc": "Odisha", "gpsc": "Gujarat", "gsssb": "Gujarat",
    "mpsc": "Maharashtra", "ukpsc": "Uttarakhand", "uksssc": "Uttarakhand",
    "jpsc": "Jharkhand", "jssc": "Jharkhand", "appsc": "Andhra Pradesh",
    "tspsc": "Telangana", "tgpsc": "Telangana", "dsssb": "Delhi",
}

QUALS = [
    ("8th Pass", r"\b8th\b|\beighth\b"),
    ("10th Pass", r"\b10th\b|matriculation|\bmetric\b"),
    ("12th Pass", r"\b12th\b|intermediate|\b10\s?\+\s?2\b|higher secondary"),
    ("ITI", r"\biti\b"),
    ("Diploma", r"\bdiploma\b|polytechnic"),
    ("Graduate", r"graduat|\bbachelor|\bb\.?sc\b|\bb\.?com\b|\bdegree\b"),
    ("Post Graduate", r"post[\s-]*graduat|\bm\.?sc\b|\bm\.?com\b|\bmaster|\bmba\b|\bpgdm\b"),
    ("B.Tech / BE", r"b\.?\s?tech|engineering|\bb\.e\b"),
    ("Medical / Nursing", r"mbbs|nursing|\bgnm\b|\banm\b|pharma|\bbds\b|medical officer|\bayush\b"),
    ("Teaching (B.Ed/TET)", r"\bb\.?\s?ed\b|\bctet\b|\btet\b|d\.?el\.?ed|teacher"),
    ("Law", r"\bllb\b|\blaw\b"),
]

GOVT_KW = re.compile(r"(?i)\bgovt\b|government|sarkari|\bpsc\b|\bssc\b|railway|\bbank\b|police|army|navy|air force|commission|department|ministry|university|court|\bnhm\b|\bsrb\b")
PRIVATE_KW = re.compile(r"(?i)\bprivate\b|walk[\s-]*in|\bpvt\b|\bmnc\b|work from home|\bwfh\b")
CENTRAL_KW = re.compile(r"(?i)\bssc\b|upsc|railway|\brrb\b|\brrc\b|ibps|\bsbi\b|\brbi\b|india post|postal|\barmy\b|\bnavy\b|air force|drdo|isro|\bnta\b|\bbsf\b|\bcrpf\b|\bcisf\b|\bitbp\b|\bssb\b|nabard|\bsebi\b|\blic\b|\bepfo\b|\besic\b|\baiims\b|\bbarc\b|\bongc\b|\bntpc\b|\bbhel\b|\bgail\b|coal india|\bcentral\b|all india")
DISTRICT_KW = re.compile(r"(?i)district|zilla|zila|jila|collector|tehsil|taluk|\bblock\b|panchayat|municipal|nagar palika|anganwadi")
STATE_KW = re.compile(r"(?i)\bstate\b")

MONTHS = "jan feb mar apr may jun jul aug sep oct nov dec".split()
DATE_PAT = r"(\d{1,2}(?:st|nd|rd|th)?[\s/\-.,]+(?:\d{1,2}|[A-Za-z]{3,9})[\s/\-.,]+\d{2,4}|[A-Za-z]{3,9}\s+\d{1,2},?\s+\d{4})"
LAST_RE = re.compile(r"(?i)(?:last\s*date|closing\s*date|end\s*date|last\s*day|apply\s*(?:online\s*)?(?:till|before|by)).{0,40}?" + DATE_PAT)


# ---------------------------------------------------------------- helpers
def get(url):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
        return r.read()


def text_of(s):
    s = re.sub(r"(?is)<(script|style).*?</\1>", " ", s or "")
    s = re.sub(r"(?s)<[^>]+>", " ", s)
    return re.sub(r"\s+", " ", html.unescape(s)).strip()


def month_num(name):
    n = name[:3].lower()
    return MONTHS.index(n) + 1 if n in MONTHS else None


def parse_date_text(s):
    s = re.sub(r"(?i)(\d)(st|nd|rd|th)\b", r"\1", s.strip())
    d = mo = y = None
    m = re.match(r"^(\d{1,2})[\s/\-.,]+(\d{1,2})[\s/\-.,]+(\d{2,4})$", s)
    if m:
        d, mo, y = (int(x) for x in m.groups())
    else:
        m = re.match(r"^(\d{1,2})[\s/\-.,]+([A-Za-z]{3,9})[\s/\-.,]+(\d{2,4})$", s)
        if m:
            d, mo, y = int(m.group(1)), month_num(m.group(2)), int(m.group(3))
        else:
            m = re.match(r"^([A-Za-z]{3,9})\s+(\d{1,2}),?\s+(\d{2,4})$", s)
            if m:
                mo, d, y = month_num(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (d and mo and y):
        return None
    if y < 100:
        y += 2000
    try:
        return dt.date(y, mo, d)
    except ValueError:
        return None


def find_last_date(text):
    today = dt.date.today()
    for m in LAST_RE.finditer(text):
        d = parse_date_text(m.group(1))
        if d and today.year - 1 <= d.year <= today.year + 2:
            return d
    return None


def find_age(text):
    for m in re.finditer(r"(?i)\bage\b", text):
        win = text[m.end():m.end() + 120]
        r = re.search(r"(?<![\d/.\-])(\d{2})\s*(?:to|-|–|—|and)\s*(\d{2})(?![\d/])", win)
        if r:
            a, b = int(r.group(1)), int(r.group(2))
            if 14 <= a < b <= 70:
                return a, b
        r = re.search(r"(?i)(?:upto|up to|maximum|max\.?|not exceed\w*|below)\s*(\d{2})\b", win)
        if r and 18 <= int(r.group(1)) <= 70:
            return None, int(r.group(1))
    return None


def find_quals(text):
    return [name for name, pat in QUALS if re.search(pat, text or "", re.I)]


def find_state(text):
    low = text.lower()
    for s in STATES:
        if re.search(r"\b" + s.lower() + r"\b", low):
            return s
    for k, v in STATE_ALIASES.items():
        if re.search(r"\b" + k + r"\b", low):
            return v
    return ""


def find_district(text):
    m = re.search(r"District\s+([A-Z][a-z]{2,})", text) or re.search(r"([A-Z][a-z]{2,})\s+(?:District|Zilla)", text)
    return m.group(1) if m else ""


def find_notification(body):
    best, best_score = None, 0
    for href, label in re.findall(r'(?is)<a\b[^>]*?href=["\']([^"\']+)["\'][^>]*>(.*?)</a>', body):
        if not href.startswith("http"):
            continue
        if re.search(r"(?i)telegram|whatsapp|facebook|youtube|twitter|instagram|t\.me/", href):
            continue
        lab = text_of(label).lower()
        score = 0
        if href.lower().split("?")[0].endswith(".pdf"):
            score += 3
        if "notification" in lab:
            score += 2
        if re.search(r"official|advert|advt|notice", lab):
            score += 1
        if score > best_score:
            best, best_score = href, score
    return best


def parse_feed(xml_bytes):
    root = ET.fromstring(xml_bytes)
    items = []
    for it in root.iter():
        if it.tag.split("}")[-1] not in ("item", "entry"):
            continue
        d = {"title": "", "link": "", "date": "", "desc": ""}
        for ch in it:
            t = ch.tag.split("}")[-1]
            if t == "title":
                d["title"] = (ch.text or "").strip()
            elif t == "link":
                if ch.attrib.get("rel", "alternate") != "alternate":
                    continue
                d["link"] = (ch.text or ch.attrib.get("href", "")).strip()
            elif t in ("pubDate", "published", "updated", "date"):
                d["date"] = d["date"] or (ch.text or "").strip()
            elif t in ("description", "summary", "content", "encoded"):
                d["desc"] += " " + (ch.text or "")
        if d["title"] and d["link"]:
            items.append(d)
    return items


def feed_date(s):
    if not s:
        return None
    try:
        return parsedate_to_datetime(s).date()
    except Exception:
        pass
    try:
        return dt.date.fromisoformat(s[:10])
    except Exception:
        return None


# ---------------------------------------------------------------- build
def build_job(item, src):
    title = text_of(item["title"])
    desc = text_of(item["desc"])
    base = f"{title} {desc}"

    if src["sector"] == "Private":
        sector = "Private"
    elif PRIVATE_KW.search(base) and not GOVT_KW.search(base):
        sector = "Private"
    else:
        sector = "Government"

    state = find_state(base)
    district = find_district(f"{title} {desc}")
    if sector == "Private":
        level = "N/A"
    elif district or DISTRICT_KW.search(base):
        level = "District"
    elif CENTRAL_KW.search(base):
        level = "Central"
    elif state or STATE_KW.search(base):
        level = "State"
    else:
        level = "Other"

    age = find_age(base)
    last = find_last_date(base)
    posted = feed_date(item["date"]) or dt.date.today()
    return {
        "id": hashlib.sha1(item["link"].strip().lower().encode()).hexdigest()[:12],
        "title": title,
        "sector": sector,
        "level": level,
        "state": state,
        "district": district,
        "quals": find_quals(f"{title} {desc[:600]}"),
        "age_min": age[0] if age else None,
        "age_max": age[1] if age else None,
        "last_date": last.isoformat() if last else None,
        "posted": posted.isoformat(),
        "source": src["name"],
        "link": item["link"].strip(),
        "notification": item["link"].strip(),
        "detail": False,
    }


def enrich(job):
    job["detail"] = True
    try:
        page = get(job["link"]).decode("utf-8", "ignore")
    except Exception:
        return
    m = re.search(r"(?is)<article\b.*?</article>", page)
    body = m.group(0) if m else page
    text = text_of(body)
    if not job["last_date"]:
        d = find_last_date(text)
        if d:
            job["last_date"] = d.isoformat()
    if job["age_max"] is None:
        a = find_age(text)
        if a:
            job["age_min"], job["age_max"] = a
    if not job["quals"]:
        qt = " ".join(re.findall(r"(?i)(?:educational\s*qualification|qualification|eligibility)s?\s*[:\-–]\s*([^|]{0,200})", text))
        job["quals"] = find_quals(qt)
    n = find_notification(body)
    if n:
        job["notification"] = n


def main():
    today = dt.date.today()
    old = {}
    try:
        with open(OUT, encoding="utf-8") as f:
            old = {j["id"]: j for j in json.load(f).get("jobs", [])}
    except Exception:
        pass

    def load_feed(src):
        try:
            return src, parse_feed(get(src["url"])), None
        except Exception as e:
            return src, [], str(e)[:120]

    with ThreadPoolExecutor(6) as ex:
        results = list(ex.map(load_feed, FEEDS))

    status, new = [], {}
    for src, items, err in results:
        status.append({"source": src["name"], "items": len(items), "error": err})
        for it in items:
            job = build_job(it, src)
            if job["id"] not in old and job["id"] not in new:
                new[job["id"]] = job

    jobs = {**old, **new}
    todo = sorted((j for j in jobs.values() if not j.get("detail")),
                  key=lambda j: j["posted"], reverse=True)[:MAX_DETAIL]
    with ThreadPoolExecutor(8) as ex:
        list(ex.map(enrich, todo))

    keep = []
    for j in jobs.values():
        if j["last_date"]:
            if dt.date.fromisoformat(j["last_date"]) < today - dt.timedelta(days=KEEP_EXPIRED_DAYS):
                continue
        elif dt.date.fromisoformat(j["posted"]) < today - dt.timedelta(days=KEEP_UNDATED_DAYS):
            continue
        keep.append(j)
    keep.sort(key=lambda j: j["posted"], reverse=True)

    out = {
        "updated": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "sources": status,
        "jobs": keep,
    }
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
    print(f"{len(keep)} jobs saved ({len(new)} new)")
    for s in status:
        print(" ", s)


if __name__ == "__main__":
    main()
