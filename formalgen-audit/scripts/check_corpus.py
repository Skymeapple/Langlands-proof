import csv, json, sys, time, urllib.parse, urllib.request, difflib, html, re
root = sys.argv[1]; out = sys.argv[2]
rows = [dict(r, list=f) for f in ('bioinspired', 'physics') for r in csv.DictReader(open(f'{root}/corpus/{f}.csv'))]
dois = sorted({r['doi'].lower() for r in rows if r['doi']})
found = {}
def fetch(batch, tries=4):
    q = urllib.parse.urlencode({'filter': ','.join('doi:'+d for d in batch), 'select': 'DOI,title,type,published', 'rows': 100})
    req = urllib.request.Request('https://api.crossref.org/works?'+q, headers={'User-Agent': 'formalgen-audit/1.0'})
    for k in range(tries):
        try:
            return json.load(urllib.request.urlopen(req, timeout=60))['message']['items']
        except Exception as e:
            err = e; time.sleep(2**k)
    raise err
for i in range(0, len(dois), 40):
    for it in fetch(dois[i:i+40]): found[it['DOI'].lower()] = it
    time.sleep(0.3)
# Crossref's filter can miss DOIs that need exact-case lookup; retry missing ones individually.
for d in [d for d in dois if d not in found]:
    try:
        req = urllib.request.Request('https://api.crossref.org/works/'+urllib.parse.quote(d, safe='/'), headers={'User-Agent':'formalgen-audit/1.0'})
        it = json.load(urllib.request.urlopen(req, timeout=60))['message']; found[d] = it
    except Exception as e: pass
    time.sleep(0.3)
norm = lambda s: re.sub(r'[^a-z0-9]', '', html.unescape(re.sub(r'<[^>]+>', '', s)).lower())
res = []
for r in rows:
    d = r['doi'].lower()
    if not d: res.append(dict(r, status='no_doi')); continue
    it = found.get(d)
    if not it: res.append(dict(r, status='doi_not_found')); continue
    t = (it.get('title') or [''])[0]
    a, b = norm(r['title']), norm(t)
    score = 1.0 if a == b else difflib.SequenceMatcher(None, a, b).ratio()
    res.append(dict(r, crossref_title=t, type=it.get('type'), score=round(score, 3),
                    status='match' if score >= 0.9 or (a and a in b) or (b and b in a) else 'title_differs'))
json.dump(res, open(out, 'w'), indent=1, ensure_ascii=False)
from collections import Counter
print('rows', len(res), 'unique DOIs', len(dois), 'resolved', sum(d in found for d in dois))
print(Counter(x['status'] for x in res))
for x in res:
    if x['status'] in ('title_differs', 'doi_not_found'): print(x['status'], x['doi'], '|', x['title'][:70], '| crossref:', x.get('crossref_title','')[:70], x.get('score',''))
