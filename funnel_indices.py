"""Independent formulas and exact surveys of the two literary tracks."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
import random

from edge_dimensions import bfs, floyd, neighbors, exact_by_masks, exact_by_signatures, verdict

def fundamental_disjoint(adj, edges):
    parent={0:None}
    stack=[0]
    while stack:
        u=stack.pop()
        for v in adj[u]:
            if v not in parent:
                parent[v]=u
                stack.append(v)
    tree={tuple(sorted((v,u))) for v,u in parent.items() if u is not None}
    def route(v):
        path=set()
        while parent[v] is not None:
            w=parent[v]
            path.add(tuple(sorted((v,w))))
            v=w
        return path
    used=set()
    for x,y in set(edges)-tree:
        cycle=(route(x)^route(y))|{(x,y)}
        if cycle & used:return False
        used.update(cycle)
    return True

def simple_cycle_count(adj):
    n=len(adj)
    def dfs(start,path):
        u=path[-1]
        total=int(len(path)>=3 and start in adj[u] and path[1]<u)
        for v in adj[u]:
            if v>start and v not in path:
                total+=dfs(start,(*path,v))
        return total
    return sum(dfs(s,(s,)) for s in range(n))

def matching_dp(adj):
    @cache
    def visit(mask):
        if not mask:return 0
        v=(mask & -mask).bit_length()-1
        rest=mask ^ (1<<v)
        best=visit(rest)
        for u in adj[v]:
            if rest & (1<<u):
                best=max(best,1+visit(rest ^ (1<<u)))
        return best
    return visit((1<<len(adj))-1)

def matching_subsets(n,edges):
    for k in range(n//2,-1,-1):
        for chosen in combinations(edges,k):
            if len({v for e in chosen for v in e})==2*k:return k
    raise AssertionError("empty matching")

def domination_by_sets(adj):
    n=len(adj)
    for k in range(1,n+1):
        for chosen in combinations(range(n),k):
            dominated=set(chosen)
            for v in chosen:dominated.update(adj[v])
            if len(dominated)==n:return k
    raise AssertionError("whole vertex set")

def domination_dp(adj):
    full=(1<<len(adj))-1
    best={0:0}
    for v,row in enumerate(adj):
        covered=(1<<v)|sum(1<<u for u in row)
        for before,size in list(best.items()):
            target=before|covered
            best[target]=min(best.get(target,len(adj)+1),size+1)
    return best[full]

def edge_scores(n,edges,rank):
    adj=neighbors(n,edges)
    deg=list(map(len,adj))
    d=[bfs(adj,[v]) for v in range(n)]
    ref=floyd(n,edges)
    if tuple(d)!=ref:raise AssertionError("different vertex distances")
    if max(deg)>4 or len(edges)!=n+rank-1:raise ValueError("graph class")
    result={}
    if rank==1:
        lz=sum((n-1-x)*x*x for x in deg)
        other_lz=sum(deg[x]**2+deg[y]**2 for x,y in combinations(range(n),2) if y not in adj[x])
        c3=sum(abs(deg[x]**3-deg[y]**3) for x,y in edges)
        cut=sum(((h+1)**3-h**3)*sum((deg[x]<=h)!=(deg[y]<=h) for x,y in edges) for h in range(1,4))
        sdd=sum((Fraction(deg[x],deg[y])+Fraction(deg[y],deg[x]) for x,y in edges),start=Fraction())
        extra={(1,2):6,(1,3):16,(1,4):27,(2,3):2,(2,4):6,(3,4):1}
        scaled=24*n+sum(extra.get(tuple(sorted((deg[x],deg[y]))),0) for x,y in edges)
        matching=matching_dp(adj)
        dom=domination_by_sets(adj)
        assert (lz,c3,12*sdd,matching,dom)==(other_lz,cut,scaled,matching_subsets(n,edges),domination_dp(adj))
        p=deg.count(1)
        result={"B1":c3,f"B3/nu={matching}/gamma={dom}":lz,f"B4/leaves={p}":sdd}
        if p>=6 and p%2==0:
            upper=2*n+Fraction(min(33*p,12*n+9*p),12)
            assert sdd<=upper
    if rank==2:
        gut=sum((deg[u]*deg[v])**2*d[u][v]**3 for u,v in combinations(range(n),2))
        layers=0
        for h in range(1, max(map(max,ref))+1):
            layers+=((h**3-(h-1)**3)*sum(deg[u]**2*deg[v]**2 for u in range(n) for v in range(u) if ref[u][v]>=h))
        assert gut==layers
        result["B5"]=gut
        cactus=fundamental_disjoint(adj,edges)
        assert cactus==(simple_cycle_count(adj)==rank)
        if cactus:
            spi=sum(sum(d[u][t]<d[v][t] for t in range(n))**2 for e in edges for u,v in (e,e[::-1]))
            # Count ordered pairs of observers that both prefer the same end.
            score=0
            for u,v in edges:
                left=sum(1<<t for t in range(n) if ref[t][u]<ref[t][v])
                right=sum(1<<t for t in range(n) if ref[t][v]<ref[t][u])
                for t in range(n):
                    score+=(left if left&(1<<t) else right if right&(1<<t) else 0).bit_count()
            assert spi==score
            result["A1"]=spi
    if rank==3:
        sv=se=0
        for u,v in edges:
            a=sum(d[u][w]<d[v][w] for w in range(n))
            b=sum(d[u][w]>d[v][w] for w in range(n))
            sv+=a*b
            sides=[min(d[u][x],d[u][y])-min(d[v][x],d[v][y]) for x,y in edges]
            se+=sum(z<0 for z in sides)*sum(z>0 for z in sides)
        vcount=[[0,0] for e in edges]
        ecount=[[0,0] for e in edges]
        def observe(row,counts):
            for i,(u,v) in enumerate(edges):
                if row[u]!=row[v]:counts[i][row[v]<row[u]]+=1
        for row in ref:observe(row,vcount)
        for e in edges:observe(bfs(adj,e),ecount)
        alt=sum(a*b for a,b in vcount)-sum(a*b for a,b in ecount)
        assert sv-se==alt
        result["B2"]=alt
    return result

def string_value(a):
    return str(a) if isinstance(a,Fraction) and a.denominator!=1 else int(a)

def record(stats,n,edges,values):
    for label,value in values.items():
        key=label+f"/n={n}"
        if key not in stats:
            stats[key]={"graphs":0,"min":value,"max":value,"min_count":0,"max_count":0,
                        "min_edges":edges,"max_edges":edges}
        row=stats[key]
        row["graphs"]+=1
        for op in ("min","max"):
            improved=value<row[op] if op=="min" else value>row[op]
            if improved:
                row[op]=value
                row[op+"_count"]=0
                row[op+"_edges"]=edges
            if value==row[op]:row[op+"_count"]+=1

def mostar(edges,d):
    n=len(d)
    return sum(abs(sum((d[u][w]<d[v][w])-(d[u][w]>d[v][w]) for w in range(n))) for u,v in edges)

def line_trial(n,edges,root,t):
    es=tuple(sorted((*edges,tuple(sorted((root,n))),*((j,j+1) for j in range(n,n+t-1)))))
    order=n+t
    a=neighbors(order,es)
    d=[bfs(a,[v]) for v in range(order)]
    line=tuple((i,j) for i,j in combinations(range(len(es)),2) if set(es[i])&set(es[j]))
    la=neighbors(len(es),line)
    ld=[bfs(la,[v]) for v in range(len(es))]
    result=mostar(line,ld)-mostar(es,d)
    fd=floyd(order,es)
    def imbalance(u,v,rows):
        l=r=0
        for row in rows:
            l+=row[u]<row[v]
            r+=row[u]>row[v]
        return abs(l-r)
    edge_dist=[tuple(0 if i==j else 1+min(fd[u][v] for u in e for v in f) for j,f in enumerate(es)) for i,e in enumerate(es)]
    assert tuple(ld)==tuple(edge_dist)
    assert result==sum(imbalance(i,j,edge_dist) for i,j in line)-sum(imbalance(u,v,fd) for u,v in es)
    return result

def square_chain(c,tip=True):
    es=[]
    for i in range(c):
        a=4*i
        es.extend([(a,a+1),(a+1,a+2),(a+2,a+3),(a,a+3)])
        if i:es.append((a-2,a))
    if tip:es.append((4*c-2,4*c))
    return 4*c+int(tip),tuple(sorted(es))

def rooted_census(bin_for,stream,decode):
    records=Counter()
    examples={}
    for n in range(4,8):
        for c in (1,3):
            if 2*(n+c-1)>3*n:continue
            for row in stream(bin_for("geng"),["-cq","-D3",str(n),f"{n+c-1}:{n+c-1}"]):
                _,es=decode(row)
                a=neighbors(n,es)
                for root in range(n):
                    if len(a[root])!=2:continue
                    m=len(es)
                    values=tuple(line_trial(n,es,root,t) for t in range(m,m+4))
                    key=f"c={c}/n={n}"
                    records[key+"/roots"]+=1
                    if not any(values):
                        records[key+"/zero_on_four_lengths"]+=1
                        examples.setdefault(key,{"root":root,"edges":es,"t":list(range(m,m+4)),"differences":values})
    classic=[]
    for c in (1,3,5):
        n,es=square_chain(c)
        m=len(es)
        classic.append({"c":c,"n":n,"m":m,"root":0,"t":list(range(m,m+4)),
                        "differences":[line_trial(n,es,0,t) for t in range(m,m+4)]})
    return {"root_counts":dict(records),"first_matches":examples,"square_chains":classic}

def local_scores():
    rng=random.Random(20261130)
    outcomes=[]
    for rank in (1,2,3):
        n=12
        base=tuple(sorted((*((v,v+1) for v in range(n-1)),(0,n-1),*((i,i+5) for i in range(rank-1)))))
        focus={1:"B1",2:"B5",3:"B2"}[rank]
        edges=base
        start=edge_scores(n,edges,rank)[focus]
        current=start
        tested=0
        for _ in range(160):
            old=rng.randrange(len(edges))
            remaining=edges[:old]+edges[old+1:]
            u,v=sorted(rng.sample(range(n),2))
            if (u,v) in remaining:continue
            trial=tuple(sorted((*remaining,(u,v))))
            adj=neighbors(n,trial)
            if max(map(len,adj))>4:continue
            try:bfs(adj,[0])
            except ValueError:continue
            score=edge_scores(n,trial,rank)[focus]
            tested+=1
            if score>=current:
                edges,current=trial,score
        outcomes.append({"rank":rank,"objective":focus,"n":n,"evaluated":tested,
                         "start":string_value(start),"best":string_value(current),"best_edges":edges})
    return outcomes

def cactus_control(a,b,mode):
    # First cycle is 0..2a. The second either shares vertex 0 or has its own root.
    first=list(range(2*a+1))
    start=2*a+1
    second=([0]+list(range(start,start+2*b)) if mode!="bridge" else list(range(start,start+2*b+1)))
    all_edges=[]
    for cycle in (first,second):
        all_edges.extend(tuple(sorted((u,v))) for u,v in zip(cycle,cycle[1:]+cycle[:1]))
    n=max(second)+1
    if mode=="bridge":all_edges.append((0,second[0]))
    if mode=="leaf":
        all_edges.append((a,n))
        n+=1
    return n,tuple(sorted(all_edges))

def census(bin_for,stream,decode,parent):
    counts={}
    stats={}
    for rank,bounds in ((1,(3,10)),(2,(4,10)),(3,(4,9))):
        for n in range(bounds[0],bounds[1]+1):
            count=0
            for row in stream(bin_for("geng"),["-cq","-D4",str(n),f"{n+rank-1}:{n+rank-1}"]):
                _,es=decode(row)
                scores=edge_scores(n,es,rank)
                record(stats,n,es,scores)
                count+=1
            counts[f"rank={rank}/n={n}"]=count
    for row in stats.values():
        row["min"]=string_value(row["min"])
        row["max"]=string_value(row["max"])
    trees={}
    for n in range(2,13):
        hist=Counter()
        examples=[]
        for line in stream(bin_for("gentreeg"),["-qp","-D4",str(n)]):
            _,es=parent(line)
            a,b=exact_by_masks(n,es),exact_by_signatures(n,es)
            assert a[:2]==b[:2]
            hist[str(a[0])]+=1
            if verdict(*a[:2]):
                examples.append({"edges":es,"epd":a[1],"edim":a[0],"partition":a[2],"landmarks":b[3]})
        trees[str(n)]={"hist_edim":dict(hist),"graphs":sum(hist.values()),"violations":examples}
    controls=[]
    for a,b in ((1,1),(1,3),(2,2),(2,4),(3,4)):
        for mode in ("shared","bridge","leaf"):
            n,es=cactus_control(a,b,mode)
            expected=4*(a+b)**3+2*(a+b)**2+4*(a+b-1)*a*b
            if mode!="shared":expected+=8*(a+b)**2+6*(a+b)+2
            assert edge_scores(n,es,2)["A1"]==expected
            controls.append({"a":a,"b":b,"mode":mode,"n":n,"SPI":expected})
    print("unrooted funnel",sum(counts.values()),"graphs; rooted cores next",flush=True)
    return {"unrooted_counts":counts,"extrema":stats,"trees":trees,"A1_controls":controls,
            "A2":rooted_census(bin_for,stream,decode),"local_edge_relocations":local_scores()}

