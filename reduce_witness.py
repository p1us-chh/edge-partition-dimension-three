"""Local witness reduction. Each accepted partition is checked from the edge list."""
from itertools import combinations
from random import Random
from edge_dimensions import bfs, floyd, fork_tree, neighbors, collision_mask

def accepts(adj, edges, colors):
    if set(colors)!={0,1,2}:return False
    rows=[bfs(adj,[i for i,c in enumerate(colors) if c==k]) for k in range(3)]
    signatures={tuple(min(row[u],row[v]) for row in rows) for u,v in edges}
    return len(signatures)==len(edges)

def singleton_basis(adj,edges):
    rows=[bfs(adj,[i]) for i in range(len(adj))]
    masks=[collision_mask([min(row[x],row[y]) for x,y in edges]) for row in rows]
    full=(1<<(len(edges)*(len(edges)-1)//2))-1
    for k in range(len(adj)+1):
        for subset in combinations(range(len(adj)),k):
            dup=full
            for v in subset:dup&=masks[v]
            if not dup:return subset
    raise AssertionError("all vertices must separate all edges")

def direct_basis(n,edges):
    d=floyd(n,edges)
    by_edge=[tuple(min(d[v][u],d[v][w]) for v in range(n)) for u,w in edges]
    for k in range(n+1):
        for elems in combinations(range(n),k):
            if len({tuple(row[v] for v in elems) for row in by_edge})==len(edges):
                return elems
    raise AssertionError("no finite metric basis")

def contract(n,edges,colors,x,y,new_color):
    u,v=sorted((x,y))
    def ren(t):
        return u if t==v else t-int(t>v)
    es={tuple(sorted((ren(a),ren(b)))) for a,b in edges if {a,b}!={u,v}}
    cs=list(colors)
    cs[u]=new_color
    del cs[v]
    return n-1,tuple(sorted(es)),tuple(cs)

def suggest(n,edges,colors,rng):
    # Test forced merges with the given partition first. Also try recoloring one vertex.
    if accepts(neighbors(n,edges),edges,colors):return colors
    positions=list(range(n))
    rng.shuffle(positions)
    for v in positions:
        for c in range(3):
            if colors[v]==c:continue
            variant=colors[:v]+(c,)+colors[v+1:]
            if accepts(neighbors(n,edges),edges,variant):return variant
    return None

def inspect(n,edges,colors):
    adj=neighbors(n,edges)
    primary=singleton_basis(adj,edges)
    other=direct_basis(n,edges)
    assert len(primary)==len(other)>=4
    d=floyd(n,edges)
    parts=[[v for v,c in enumerate(colors) if c==k] for k in range(3)]
    scores=[[min(min(d[x][v],d[y][v]) for v in part) for part in parts] for x,y in edges]
    assert len(set(map(tuple,scores)))==len(edges) and accepts(adj,edges,colors)
    assert max(map(len,adj))>=3
    return {"n":n,"edges":edges,"degrees":list(map(len,adj)),"partition":parts,
            "epd":3,"edim":len(primary),"landmarks":other,"signatures":scores,
            "epd_lower_bound":"Degree at least three, DML Theorem 2.3."}

def landmark_constraints(rows):
    """Every resolving set must meet the difference set of every pair of rows."""
    witnesses = {}
    for i, j in combinations(range(len(rows)), 2):
        different = frozenset(v for v, (a, b) in enumerate(zip(rows[i], rows[j])) if a != b)
        assert different
        witnesses.setdefault(different, (i, j))
    minimal = sorted((s for s in witnesses if not any(t < s for t in witnesses)),
                     key=lambda s: (len(s), sorted(s)))
    components = []
    for s in minimal:
        together = [group for group in components if any(s & t for t in group)]
        for group in together:
            components.remove(group)
        components.append([s, *(t for group in together for t in group)])
    report = []
    for group in components:
        vertices = sorted(set.union(*(set(t) for t in group)))
        basis = next(x for k in range(len(vertices) + 1) for x in combinations(vertices, k)
                     if all(set(x) & t for t in group))
        report.append({"vertices": vertices, "least_landmarks": len(basis),
                       "constraints": [{"edge_indices": witnesses[t], "distinguishers": sorted(t)}
                                       for t in group]})
    return report

def finite_certificate(item):
    n=item["n"]
    es=tuple(tuple(e) for e in item["edges"])
    adj=neighbors(n,es)
    d=[bfs(adj,[x]) for x in range(n)]
    assert tuple(d)==floyd(n,es)
    for root,row in enumerate(d):
        assert all((row[v]==0)==(v==root) for v in range(n))
        assert all(abs(row[x]-row[y])<=1 for x,y in es)
        assert all(v==root or any(row[u]+1==row[v] for u in adj[v]) for v in range(n))
    obs=[[min(row[u],row[v]) for row in d] for u,v in es]
    def first_collision(columns):
        seen={}
        for i,row in enumerate(obs):
            key=tuple(row[v] for v in columns)
            if key in seen:return [seen[key],i]
            seen[key]=i
        return None
    parts=item["partition"]
    assert set.union(*(set(group) for group in parts))==set(range(n)) and sum(map(len,parts))==n
    block_scores=[[min(row[v] for v in group) for group in parts] for row in obs]
    assert len(set(map(tuple,block_scores)))==len(es)
    assert first_collision(item["landmarks"]) is None
    constraints=landmark_constraints(obs)
    assert sum(c["least_landmarks"] for c in constraints)==item["edim"]
    smaller=[]
    for group in combinations(range(n),item["edim"]-1):
        collision=first_collision(group)
        assert collision is not None
        smaller.append({"landmarks":group,"indistinguishable_edge_indices":collision})
    bipartitions=0
    full=(1<<n)-1
    for left in range(1,full,2):
        right=full^left
        l=[v for v in range(n) if left & (1<<v)]
        r=[v for v in range(n) if right & (1<<v)]
        signatures={(min(row[v] for v in l),min(row[v] for v in r)) for row in obs}
        assert len(signatures)<len(es)
        bipartitions+=1
    return {"n":n,"m":len(es),"vertices":list(range(n)),"ordered_edges":es,
            "degrees":[len(row) for row in adj],"max_degree":max(map(len,adj)),
            "distance_matrix":d,"epd":3,"edim":item["edim"],"partition":parts,
            "edge_to_partition_distances":block_scores,"landmark_basis":item["landmarks"],
            "edge_to_landmark_distances":[[row[v] for v in item["landmarks"]] for row in obs],
            "landmark_hitting_constraints":constraints,
            "checked_nonresolving_bipartitions":bipartitions,
            "all_smaller_basis_obstructions":smaller}

def reduce_witness(beam_width=10):
    rng=Random(1047)
    n,es=fork_tree(4)
    cols=[1]*n
    cols[0]=2
    for i in range(4):
        a=9+3*i
        cols[a]=cols[a+1]=0
    beam=[(n,es,tuple(cols))]
    results=[inspect(*beam[0])]
    attempted=0
    while beam:
        next_beam=[]
        known=set()
        rng.shuffle(beam)
        for n,edges,colors in beam:
            pairs=list(combinations(range(n),2))
            rng.shuffle(pairs)
            for x,y in pairs:
                for c in sorted({colors[x],colors[y]}):
                    new,changed,cc=contract(n,edges,colors,x,y,c)
                    if changed in known:continue
                    adj=neighbors(new,changed)
                    if max(map(len,adj))>4:continue
                    attempted+=1
                    cc=suggest(new,changed,cc,rng)
                    if cc is None:continue
                    if len(singleton_basis(adj,changed))<4:continue
                    known.add(changed)
                    next_beam.append((new,changed,cc))
        if not next_beam:break
        rng.shuffle(next_beam)
        beam=next_beam[:beam_width]
        results.append(inspect(*beam[0]))
    return {"seed":1047,"beam_width":beam_width,"attempted":attempted,"chain":results}

