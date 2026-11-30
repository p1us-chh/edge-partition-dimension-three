"""Exact graph search with nauty. No nonstandard Python packages are required."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from edge_dimensions import exact_by_masks, exact_by_signatures, fork_certificate, verdict

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"results"/"search.json"

def nauty_bin(name):
    user=os.environ.get("NAUTY_BIN")
    locations=([Path(user)/name] if user else [])
    found=shutil.which(name)
    if found:locations.append(Path(found))
    if os.name=="nt":
        locations.extend(p.with_suffix(".exe") for p in locations.copy() if not p.suffix)
        locations.append(Path(tempfile.gettempdir())/"chemgraph-gupta-tools"/"conda293"/"Library"/"bin"/(name+".exe"))
    for item in locations:
        if item.is_file():return item
    raise FileNotFoundError("set NAUTY_BIN to the directory containing "+name)

def stream(program, args):
    with subprocess.Popen([str(program),*args],stdout=subprocess.PIPE) as proc:
        try:
            for row in proc.stdout:
                yield row.rstrip(b"\r\n")
        finally:
            if proc.poll() is None:
                proc.stdout.close()
            code=proc.wait()
            if code:raise RuntimeError(f"{program.name} {args} exited {code}")

def read_g6(row):
    n=row[0]-63
    if not 1<=n<=62 or len(row)!=1+(n*(n-1)//2+5)//6:
        raise ValueError("invalid short graph6 row")
    bits=(int(ch)-63 for ch in row[1:])
    ones=(bool(c & (1<<k)) for c in bits for k in range(5,-1,-1))
    return n,tuple((u,v) for v in range(n) for u in range(v) if next(ones))

def parent_edges(row):
    parents=list(map(int,row.split()))
    return len(parents),tuple(sorted((parents[i]-1,i) for i in range(1,len(parents))))

def min_census(limit, *, individual_partitions=False):
    gen=nauty_bin("geng")
    by_n={}
    violations=[]
    for n in range(1,limit+1):
        hist=Counter()
        for row in stream(gen,["-cq","-D4",str(n)]):
            order,edges=read_g6(row)
            assert n==order
            a=exact_by_masks(n,edges)
            b=exact_by_signatures(n,edges,individual_partitions=individual_partitions)
            if a[:2]!=b[:2]:
                raise AssertionError((row,a,b))
            dim,partition=a[:2]
            label="unneeded" if partition is None else ("at_least_4" if partition==4 else str(partition))
            hist[f"edim={dim},epd={label}"]+=1
            if verdict(dim,partition):
                degrees=[sum(v in e for e in edges) for v in range(n)]
                assert max(degrees)<=4
                violations.append({"graph6":row.decode("ascii"),"n":n,"m":len(edges),"degrees":degrees,
                                   "edges":[list(e) for e in edges],"edim":dim,"epd":partition,
                                   "partition":a[2],"landmarks":b[3]})
        by_n[str(n)]={"graphs":sum(hist.values()),"histogram":dict(sorted(hist.items()))}
        print("B6",n,sum(hist.values()),"graphs;",len(violations),"violations",flush=True)
        if violations:break
    return {"generator":"geng -cq -D4 n (all connected isomorphism classes)",
            "dimension_test":"edim is exact on every graph; if 2<=edim<=3 the implication holds for any partition dimension. Other graphs get an exact test for epd=1,2,3.",
            "orders":by_n,"total":sum(row["graphs"] for row in by_n.values()),
            "minimum_order":violations[0]["n"] if violations else None,"witnesses_at_minimum":violations}

def save(data):
    OUT.parent.mkdir(exist_ok=True)
    tmp=OUT.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    tmp.replace(OUT)

def summarize_minimum(j):
    from reduce_witness import finite_certificate
    census=j["B6_minimum"]
    screened=census["witnesses_at_minimum"]
    # At the first order, prefer a chemical example of the lowest maximum degree.
    smallest=(min(screened,key=lambda g:(max(g["degrees"]),g["m"],g["graph6"]))
              if screened else j["B6_reduction"]["chain"][-1])
    orders={int(n) for n in census["orders"]}
    j["B6_best_certificate"]=finite_certificate(smallest)
    j["B6_order_certificate"]={
        "witness_order":smallest["n"],
        "all_smaller_orders_exhausted":all(n in orders for n in range(1,smallest["n"])),
        "global_scope":"DML 12 (2023), Corollary 2.3: epd = 3 forces maximum degree at most 4.",
        "exhaustive_lower_orders":{str(n):census["orders"][str(n)]["graphs"] for n in sorted(orders) if n<smallest["n"]}}

def main():
    if not __debug__:
        raise RuntimeError("run Python without -O or -OO so that all cross-checks execute")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage",choices=["minimum","funnel","all"],default="all")
    p.add_argument("--max-minimum-order",type=int,default=10)
    p.add_argument("--individual-partitions",action="store_true",
                   help="check each partition separately in the Floyd-Warshall implementation")
    args=p.parse_args()
    j=json.loads(OUT.read_text(encoding="utf8")) if OUT.is_file() else {}
    j["arithmetic"]="integers and fractions.Fraction"
    j["nauty_sha256"]={s:hashlib.sha256(nauty_bin(s).read_bytes()).hexdigest() for s in ("geng","gentreeg")}
    if args.stage in ("all","minimum"):
        from reduce_witness import reduce_witness
        j["B6_reduction"]=reduce_witness()
        j["B6_minimum"]=min_census(args.max_minimum_order,individual_partitions=args.individual_partitions)
        encoded=json.dumps(j["B6_minimum"],sort_keys=True,separators=(",",":")).encode("ascii")
        j["B6_census_sha256"]=hashlib.sha256(encoded).hexdigest()
        j["B6_fork_family"]=[fork_certificate(q) for q in [2,3,4,5,6,8,12,16]]
        summarize_minimum(j)
        save(j)
    if args.stage in ("all","funnel"):
        from funnel_indices import census
        j["funnel"]=census(nauty_bin,stream,read_g6,parent_edges)
        save(j)

if __name__=="__main__":main()

