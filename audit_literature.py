"""Refresh bibliographic metadata only. Run from any directory with standard Python."""
import argparse
import concurrent.futures as futures
import json
import re
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "results" / "literature-audit.json"
OA_CHECKPOINT = AUDIT.with_name(".openalex-pages.json")
MATCH = "https://match.pmf.kg.ac.rs/electronic_versions/"
DML = "https://www.dmlett.com/archive/v16/"
OA = "https://api.openalex.org/works"
DC = "https://api.datacite.org/dois"
AX = "https://export.arxiv.org/api/query"
REPOS = "locations.source.id:S4306400562|S4377196282|S4393918830|S4306400194"
SELECT = "id,title,doi,publication_year"
# ID, DOI, original title, original text, passage, all-source aliases, arXiv synonyms.
PAPERS = {
 "A1": ("10.47443/dml.2025.118","On the square PI index of graphs",DML+"DML25_v16_pp73-79.pdf","Problem 4.2",
        ['"square PI" AND cactus','"square PI index" AND bicyclic','"square vertex PI"','"squared PI" AND cacti'],
        'all:"square PI" OR all:"squared PI" OR all:"square vertex PI" OR (all:"Padmakar" AND all:"square" AND (all:cactus OR all:bicyclic))'),
 "A2": ("10.48550/arxiv.2610.00829","Reversing the Mostar line-graph inequality with long pendant paths","https://arxiv.org/html/2610.00829v1","Question 5.2",
        ['"Mostar" AND "line graph" AND "pendant"','"Mostar" AND "line-graph" AND "polynomial"','"Mostar" AND "cyclomatic" AND "equality"'],
        'all:Mostar AND (all:"line graph" OR all:"line-graph" OR all:"pendant paths" OR all:"cyclomatic number")'),
 "B1": ("10.46793/match.95-1.06325","Graphs with Maximum Generalized Complementary Second Zagreb Index",MATCH+"Match95/n1/match95n1_265-283.pdf","Problem 2.",
        ['"complementary second Zagreb"','"generalized Albertson" AND unicyclic','"degree power" AND irregularity AND unicyclic'],
        'all:"complementary second Zagreb" OR (all:"generalized Albertson" AND all:unicyclic) OR (all:"degree-power" AND all:irregularity AND all:unicyclic)'),
 "B2": ("10.46793/match.96-2.19725","On the Difference between Bond Additive Indices and Their Edge Versions",MATCH+"Match96/n2/match96n2_753-775.pdf","Problem 2:",
        ['"edge Szeged" AND tricyclic','"Szeged indices" AND difference AND tricyclic','"bond additive" AND "edge versions"'],
        '(all:Szeged AND (all:tricyclic OR all:"three cycles" OR (all:"edge versions" AND all:difference))) OR ti:"On the Difference between Bond Additive Indices"'),
 "B3": ("10.46793/match.95-3.06725","Recent Progress on Lanzhou Index",MATCH+"Match95/n3/match95n3_731-758.pdf","Problem 5.1.",
        ['"Lanzhou index" AND unicyclic','"forgotten coindex" AND unicyclic','"F-coindex" AND domination'],
        'all:"Lanzhou index" OR (all:"forgotten coindex" AND (all:unicyclic OR all:domination OR all:matching)) OR (all:"F-coindex" AND all:unicyclic)'),
 "B4": ("10.46793/match.90-2.263A","Symmetric Division Deg Index: Extremal Results and Bounds",MATCH+"Match90/n2/match90n2_263-299.pdf","Problem 7.",
        ['"symmetric division" AND "pendant vertices"','"symmetric division" AND "pendent vertices"','"SDD index" AND molecular AND unicyclic'],
        '(all:"symmetric division" OR all:"SDD index") AND (all:pendant OR all:pendent OR all:unicyclic OR all:molecular OR all:extremal)'),
 "B5": ("10.46793/match.89-3.583D","General Gutman Index of a Graph",MATCH+"Match89/n3/match89n3_583-603.pdf","Problem 10.",
        ['"general Gutman index" AND bicyclic','"generalized Gutman" AND bicyclic','"Gutman" AND "distance powers" AND bicyclic'],
        'all:"general Gutman index" OR (all:"generalized Gutman" AND all:bicyclic) OR (all:Gutman AND all:"distance powers" AND all:bicyclic)'),
 "B6": ("10.47443/dml.2023.010","The edge partition dimension of graphs","https://www.dmlett.com/archive/v12/DML23_v12_pp34-39.pdf","Problem 3.1.",
        ['"edge partition dimension"','"edge resolving partition" AND "edge metric dimension"','"edge-resolving partitions" AND trees'],
        'all:"edge partition dimension" OR all:"edge resolving partition" OR all:"edge-resolving partitions" OR (all:"edge metric dimension" AND all:partition)'),
 "X1": ("10.46793/match95-1.22324","The Steiner Gutman Index of Trees",MATCH+"Match95/n1/match95n1_125-139.pdf","Conjecture 1.",
        ['"Steiner Gutman" AND conjecture','"Steiner-Gutman" AND counterexample'],
        'all:"Steiner Gutman" OR all:"Steiner-Gutman"'),
 "X2": ("10.47443/dml.2025.085","On a class of graphs with equal domination and certified domination numbers",DML+"DML25_v16_pp29-34.pdf","Conjecture 4.1.",
        ['"certified domination" AND trees','"DD2" AND "certified domination"'],
        'all:"certified domination" OR all:"DD2-decompositions" OR all:"certified dominating"'),
}
NAMESPACES = {"a":"http://www.w3.org/2005/Atom","o":"http://a9.com/-/spec/opensearch/1.1/","x":"http://arxiv.org/schemas/atom"}
BROAD = {"A1":'"square PI index" OR "squared PI index"', "A2":'"Mostar" AND ("line graph" OR "line-graph" OR "pendant paths")',
         "B1":'"complementary second Zagreb"', "B2":'"edge Szeged" AND (difference OR tricyclic)',
         "B3":'"Lanzhou index" OR "forgotten coindex"', "B4":'"symmetric division deg" AND (molecular OR unicyclic OR pendant OR pendent)',
         "B5":'"general Gutman index" OR "generalized Gutman index"',
         "B6":'"edge partition dimension" OR "edge resolving partition" OR ("edge metric dimension" AND partition)',
         "X1":'"Steiner Gutman" OR "Steiner-Gutman"', "X2":'"certified domination"'}
# Publisher and repository records inspected separately when a keyword search lacked
# a forthcoming issue or when a nearby result treated a different graph invariant.
CONTEXT = {
 "A1":[("DataCite","10.5281/zenodo.23762250"),("DataCite","10.5281/zenodo.24149432")],
 "B1":[("Crossref","10.3934/math.2025721"),("Crossref","10.3390/math11010027"),
       ("Crossref","10.47443/dml.2025.192")],
 "B3":[("Crossref","10.2298/FIL2502659S"),("Crossref","10.1007/s10878-026-01465-w")],
 "B4":[("Crossref","10.1016/j.amc.2022.127438"),("Crossref","10.1016/j.amc.2023.128390"),
       ("Crossref","10.3390/math12233658")],
 "B5":[("Crossref","10.3934/math.20241470"),("Crossref","10.1016/j.dam.2025.10.039")],
 "B6":[("Crossref","10.30538/psrp-odam2024.0105"),("Crossref","10.3934/math.2025676"),
       ("Crossref","10.26554/sti.2025.10.2.313-319"),("Crossref","10.19184/ijc.2025.9.2.4"),
       ("Crossref","10.1016/j.dam.2018.05.052"),("Crossref","10.25077/jmua.15.1.63-77.2026"),
       ("Crossref","10.17485/ijst/v17i31.1955"),("Crossref","10.31181/sdmap1120246"),
       ("Crossref","10.3390/pr12091920"),("Crossref","10.62270/jirmcs.v4i1.43"),
       ("Crossref","10.1038/s41598-026-78505-2")],
 "X1":[("Crossref","10.46793/match.98-1.47726")],
 "X2":[("DataCite","10.5281/zenodo.24631376")],
}

def url(base, params):
    return base + "?" + urllib.parse.urlencode(params)

def get(address):
    for attempt in range(3):
        try:
            req = urllib.request.Request(address, headers={"User-Agent":"MolecularGraphBibliography/1.0"})
            with urllib.request.urlopen(req, timeout=40) as response:
                return response.read()
        except urllib.error.HTTPError as err:
            retry = int(err.headers.get("Retry-After","0")) if (err.headers.get("Retry-After","0")).isdigit() else 0
            if err.code not in (429,500,502,503,504) or retry>50 or attempt==2:
                raise
            time.sleep(max(3*(attempt+1), retry))
        except OSError:
            if attempt==2: raise
            time.sleep(3*(attempt+1))

def bib(title, doi=None, location=None, year=None):
    return {k:v for k,v in dict(title=title,doi=doi,url=location,year=year).items() if v}

def compact(w):
    return bib(w["title"], w.get("doi"), w["id"], w.get("publication_year"))

@cache
def repository_records():
    records=[]
    for ident in REPOS.split(":")[1].split("|"):
        loc="https://api.openalex.org/sources/"+ident
        row=json.loads(get(loc+"?select=id,display_name"))
        records.append(bib(row["display_name"],location=row["id"]))
    return records

def oa_pages(params):
    queryurl = url(OA,params)
    today=datetime.now(timezone.utc).date().isoformat()
    cache_key=today+" "+queryurl
    saved=json.loads(OA_CHECKPOINT.read_text(encoding="utf8")) if OA_CHECKPOINT.exists() else {}
    if cache_key in saved:return saved[cache_key]
    number = 1
    hits = []
    while True:
        page = json.loads(get(url(OA,{**params,"per_page":100,"select":SELECT,"page":number})))
        total = page["meta"]["count"]
        hits.extend(compact(row) for row in page["results"])
        if len(hits)>=total:break
        if not page["results"] or number>=100:raise ValueError("incomplete OpenAlex paging")
        number+=1
    if len(hits)!=total or len({i["url"] for i in hits})!=total:raise ValueError("OpenAlex paging changed; retry")
    result={"url":queryurl,"count":total,"records":hits}
    saved[cache_key]=result
    tmp=OA_CHECKPOINT.with_suffix(".tmp")
    tmp.write_text(json.dumps(saved,ensure_ascii=False)+"\n",encoding="utf8")
    tmp.replace(OA_CHECKPOINT)
    return result

def openalex_identifiers(k):
    doi=PAPERS[k][0]
    original_url=OA+"/https://doi.org/"+doi
    w=json.loads(get(original_url+"?select="+SELECT+",cited_by_count"))
    return {"original":compact(w),"url":original_url,"cited_by_count":w["cited_by_count"],
            "repositories":repository_records()}

def openalex(k):
    qs=PAPERS[k][4]
    rec=openalex_identifiers(k)
    rec["cited_by"]=oa_pages({"filter":"cites:"+rec["original"]["url"].split("/")[-1]})
    rec["searches"]=[]
    # A single Boolean union per scope retrieves every alias without charging
    # the anonymous allowance repeatedly for papers matched by several aliases.
    query=" OR ".join("("+term+")" for term in qs)
    def aliases():
        for term in qs:
            result=oa_pages({"search":term})
            rec["searches"].append({"query":term,"scope":"all",**result})
    if k in {"B2","B3","B4"}:
        aliases()
    else:
        try:
            result=oa_pages({"search":query})
        except urllib.error.HTTPError as error:
            if error.code==429:
                message=error.read().decode("utf8","replace")
                if "elevated load" not in message.lower():raise
                time.sleep(int(error.headers.get("Retry-After") or 60))
            elif error.code!=503:raise
            aliases()
        else:
            rec["searches"].append({"query":query,"scope":"all",**result})
    # The all-source union is fully paged. Intersect those exact IDs with
    # the four repository source IDs on the server, in chunks of at most 100.
    ids=sorted({w["url"].rsplit("/",1)[-1] for s in rec["searches"] for w in s["records"]})
    for start in range(0,len(ids),100):
        selected="ids.openalex:"+"|".join(ids[start:start+100])
        result=oa_pages({"filter":selected+","+REPOS})
        rec["searches"].append({"query":query,"scope":"repositories",**result})
    if not ids:
        result=oa_pages({"search":query,"filter":REPOS})
        rec["searches"].append({"query":query,"scope":"repositories",**result})
    return rec

def datacite(k):
    doi,title,_,_,qs,_=PAPERS[k]
    result=[]
    for q in dict.fromkeys(['titles.title:"'+title+'"',*qs,BROAD[k],'relatedIdentifiers.relatedIdentifier:"'+doi+'"']):
        params={"query":q,"page[size]":100}
        address=url(DC,params)
        records=[]
        while True:
            j=json.loads(get(address))
            total=j["meta"]["total"]
            for row in j["data"]:
                a=row["attributes"]
                records.append(bib(a["titles"][0]["title"],row["id"],a.get("url"),a.get("publicationYear")))
            if len(records)>=total:break
            address=j.get("links",{}).get("next")
            if not address or not j["data"]:raise ValueError("incomplete DataCite paging")
        if len(records)!=total or len({x["doi"] for x in records})!=total:raise ValueError("DataCite paging changed; retry")
        result.append({"query":q,"url":url(DC,params),"count":total,"records":records})
    return result

def arxiv(k):
    _,title,_,_,_,aliases=PAPERS[k]
    answer=[]
    for query in ['ti:"'+title+'"',aliases]:
        records=[]
        while True:
            address=url(AX,{"search_query":query,"start":len(records),"max_results":100})
            root=ET.fromstring(get(address))
            total=int(root.findtext("o:totalResults",namespaces=NAMESPACES))
            for e in root.findall("a:entry",NAMESPACES):
                def field(key):
                    return " ".join((e.findtext(key,default="",namespaces=NAMESPACES) or "").split())
                records.append(bib(field("a:title"),field("x:doi"),field("a:id"),field("a:published")[:4]))
            if len(records)>=total:break
            if not root.findall("a:entry",NAMESPACES):raise ValueError("incomplete arXiv paging")
            time.sleep(3.1)
        if len(records)!=total or len({x["url"] for x in records})!=total:raise ValueError("arXiv paging changed; retry")
        answer.append({"query":query,"url":url(AX,{"search_query":query,"max_results":100}),"count":total,"records":records})
        time.sleep(3.1)
    return answer

def primary(k):
    doi,title,address,passage,_,_=PAPERS[k]
    raw=get(address)
    paper=bib(title,doi,address)
    if raw.startswith(b"%PDF"):
        txt=subprocess.run(["pdftotext","-layout","-enc","UTF-8","-","-"],input=raw,capture_output=True,check=True).stdout.decode()
        pages=[i for i,p in enumerate(txt.split("\f"),1) if passage.lower() in " ".join(p.split()).lower()]
        if not pages:raise ValueError("label missing: "+passage)
        paper["pages_in_pdf"]=pages
    else:
        plain=" ".join(re.sub("<[^>]+>"," ",raw.decode()).split())
        if passage.lower() not in plain.lower():raise ValueError("label missing: "+passage)
    output={"query":passage,"count":1,"records":[paper]}
    nearby=[]
    for service, reference in CONTEXT.get(k,[]):
        if service=="DataCite":
            address=DC+"/"+reference
            entry=json.loads(get(address))["data"]["attributes"]
            record=bib(entry["titles"][0]["title"],reference,entry["url"],entry["publicationYear"])
        else:
            address="https://api.crossref.org/works/"+reference
            entry=json.loads(get(address))["message"]
            record=bib(entry["title"][0],reference,entry["URL"],entry["published"]["date-parts"][0][0])
        nearby.append({"query":reference,"url":address,"count":1,"records":[record]})
    if nearby:output["related_records"]=nearby
    return output

def additional_citations(k):
    doi=PAPERS[k][0]
    identifier=("ARXIV:"+doi.removeprefix("10.48550/arxiv.")
                if doi.startswith("10.48550/arxiv.") else "DOI:"+doi)
    address="https://api.semanticscholar.org/graph/v1/paper/"+identifier+"/citations"
    fields="title,year,url,externalIds"
    offset=0
    listed=[]
    while True:
        page=json.loads(get(url(address,{"fields":fields,"limit":100,"offset":offset})))
        for row in page["data"]:
            paper=row["citingPaper"]
            listed.append(bib(paper["title"],(paper.get("externalIds") or {}).get("DOI"),paper["url"],paper.get("year")))
        if "next" not in page:break
        offset=page["next"]
    records=[{"query":"Semantic Scholar citations, "+identifier,"url":url(address,{"fields":fields,"limit":100}),"count":len(listed),"records":listed}]
    address="https://opencitations.net/index/api/v2/citations/doi:"+doi
    rows=json.loads(get(address))
    records.append({"query":"OpenCitations citations, DOI "+doi,"url":address,"count":len(rows),
                    "records":[{"citing_identifiers":row["citing"],"year":row["creation"]} for row in rows]})
    return records

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("services",nargs="+",choices=["primary","datacite","arxiv","openalex","openalex_identifiers","additional_citations"])
    parser.add_argument("--ids",nargs="+",choices=PAPERS,default=list(PAPERS))
    parser.add_argument("--refresh",action="store_true",help="re-run selected complete requests")
    args=parser.parse_args()
    if args.refresh and "openalex" in args.services:OA_CHECKPOINT.unlink(missing_ok=True)
    storage=json.loads(AUDIT.read_text(encoding="utf-8")) if AUDIT.exists() else {}
    func={"primary":primary,"datacite":datacite,"arxiv":arxiv,"openalex":openalex,
          "openalex_identifiers":openalex_identifiers,"additional_citations":additional_citations}
    def worker(service):
        for k in args.ids:
            if not args.refresh and k in storage.get(service,{}):continue
            try:
                rec=func[service](k)
            except Exception as e:
                info=str(e)
                if isinstance(e,urllib.error.HTTPError):
                    info+="; Retry-After="+str(e.headers.get("Retry-After",""))+"; URL="+e.url
                yield k,None,info
                if service=="openalex" and isinstance(e,urllib.error.HTTPError) and e.code==429:
                    msg=e.read().decode("utf8","replace").lower()
                    if "elevated load" not in msg:break
                    time.sleep(int(e.headers.get("Retry-After") or 60))
            else:yield k,rec,None
    # Only the main thread writes, and each completed source is checkpointed atomically.
    import queue
    q=queue.Queue()
    def publish(s):
        try:
            for row in worker(s):q.put((s,*row))
        finally:q.put((s,None,None,None))
    with futures.ThreadPoolExecutor(max_workers=len(args.services)) as pool:
        tasks=[pool.submit(publish,s) for s in args.services]
        active=len(tasks)
        failed=False
        while active:
            s,k,rec,err=q.get()
            if k is None:
                active-=1
                continue
            if err:
                failed=True
                print(s,k,err,flush=True)
                continue
            recdate=datetime.now(timezone.utc).isoformat(timespec="seconds")
            storage.setdefault(s,{})[k]={"checked_utc":recdate,"result":rec}
            tmp=AUDIT.with_suffix(".tmp")
            tmp.write_text(json.dumps(storage,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
            tmp.replace(AUDIT)
            print(s,k,"OK",flush=True)
        for task in tasks:task.result()
    if failed or any(k not in storage.get(s,{}) for k in args.ids for s in args.services):raise SystemExit(1)
    if "openalex" in args.services and set(PAPERS)<=storage.get("openalex",{}).keys():
        OA_CHECKPOINT.unlink(missing_ok=True)

if __name__=="__main__":
    main()

