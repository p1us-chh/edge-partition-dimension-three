"""Two independent integral computations for Kuziak et al., Problem 3.1."""
from collections import deque
from functools import cache
from itertools import combinations

def neighbors(n, edges):
    rows = [set() for _ in range(n)]
    for u, v in edges:
        if not 0 <= u < v < n or v in rows[u]:
            raise ValueError("expected distinct simple undirected edges")
        rows[u].add(v)
        rows[v].add(u)
    return tuple(tuple(sorted(row)) for row in rows)

def bfs(adj, sources):
    dist = [-1] * len(adj)
    queue = deque(sources)
    for v in queue:
        dist[v] = 0
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                queue.append(v)
    if -1 in dist:
        raise ValueError("disconnected graph")
    return tuple(dist)

def floyd(n, edges):
    d = [[0 if i == j else n+1 for j in range(n)] for i in range(n)]
    for x, y in edges:
        d[x][y] = d[y][x] = 1
    for k in range(n):
        for row in d:
            dk = row[k]
            for j, dy in enumerate(d[k]):
                if dk+dy < row[j]:
                    row[j] = dk+dy
    if any(x > n for row in d for x in row):
        raise ValueError("disconnected graph")
    return tuple(map(tuple, d))

def collision_mask(values):
    """Bit (i,j) records equal distances to two different edges."""
    groups = {}
    duplicate = 0
    offset = 0
    for i, value in enumerate(values):
        old = groups.get(value, 0)
        duplicate |= old << offset
        groups[value] = old | (1 << i)
        offset += i
    return duplicate

@cache
def set_partitions(full, k):
    if k == 1:
        return ((full,),) if full else ()
    if k == 0:
        return ((),) if full == 0 else ()
    possible = []
    other = full & (full-1)
    rest = other
    while rest:
        if rest.bit_count() >= k-1:
            for tail in set_partitions(rest, k-1):
                possible.append(((full ^ rest), *tail))
        rest = (rest-1) & other
    return tuple(possible)

def exact_by_masks(n, edges):
    adj = neighbors(n, edges)
    vertex_d = [bfs(adj, [v]) for v in range(n)]
    singles = [tuple(min(d[x], d[y]) for x, y in edges) for d in vertex_d]
    masks = [collision_mask(d) for d in singles]
    all_pairs = (1 << (len(edges)*(len(edges)-1)//2)) - 1
    def resolves(t):
        remaining = all_pairs
        for v in t:
            remaining &= masks[v]
        return not remaining
    basis = next(t for k in range(n+1) for t in combinations(range(n), k) if resolves(t))
    if 2 <= len(basis) <= 3:
        return len(basis), None, None, basis
    full = (1<<n)-1
    @cache
    def values(mask):
        head = mask & -mask
        a = singles[head.bit_length()-1]
        return a if head==mask else tuple(map(min, a, values(mask ^ head)))
    @cache
    def clashes(mask):
        return collision_mask(values(mask))
    for k in range(1, min(n, 3)+1):
        for parts in set_partitions(full, k):
            common = all_pairs
            for block in parts:
                common &= clashes(block)
            if not common:
                witness = tuple(tuple(v for v in range(n) if block & (1<<v)) for block in parts)
                return len(basis), k, witness, basis
    return len(basis), 4, None, basis   # lower bound: no resolving partition with <=3 cells

@cache
def colorings(n, k):
    """Canonical surjective colorings built by assigning consecutive vertices."""
    if k > n:
        return ()
    out = []
    def extend(groups, count):
        if count == n:
            if len(groups) == k:
                out.append(tuple(tuple(g) for g in groups))
            return
        if n-count < k-len(groups):
            return
        for group in groups:
            group.append(count)
            extend(groups, count+1)
            group.pop()
        if len(groups) < k:
            extend([*groups,[count]], count+1)
    extend([], 0)
    return tuple(out)

@cache
def ball_colors(n, k):
    """For every vertex subset and color, mark all partitions that meet it there."""
    choices = colorings(n,k)
    size = (len(choices)+7)//8
    by_color = [[bytearray(size) for _ in range(n)] for _ in range(k)]
    for index,groups in enumerate(choices):
        for color,group in enumerate(groups):
            for vertex in group:
                by_color[color][vertex][index//8] |= 1 << (index%8)
    cells=[]
    for mapping in by_color:
        singles=[int.from_bytes(data,"little") for data in mapping]
        table=[0]*(1<<n)
        for mask in range(1,1<<n):
            bit=mask & -mask
            table[mask]=table[mask^bit] | singles[bit.bit_length()-1]
        cells.append(table)
    return choices,cells

def partition_by_balls(n, edges, d, k):
    # Equality of two distances to a nonempty block is equivalent to equality
    # of the block's intersection indicators for all closed integer distance balls.
    choices,tables=ball_colors(n,k)
    if not choices:return None
    full=(1<<n)-1
    balls=[]
    for u,v in edges:
        levels=[0]*n
        for w in range(n):
            levels[min(d[w][u],d[w][v])] |= 1<<w
        accum=0
        cumulative=[]
        for level in levels:
            accum|=level
            cumulative.append(accum)
            if accum==full:break
        balls.append(cumulative)
    active=(1<<len(choices))-1
    for i,e in enumerate(balls):
        for j in range(i):
            f=balls[j]
            different=0
            for radius in range(max(len(e),len(f))-1):
                a=e[radius] if radius<len(e) else full
                b=f[radius] if radius<len(f) else full
                if a!=b:
                    for table in tables:
                        different |= table[a] ^ table[b]
            active &= different
            if not active:return None
    return choices[(active & -active).bit_length()-1]

def exact_by_signatures(n, edges, *, individual_partitions=False):
    d = floyd(n, edges)
    # Grow partitions of the edge set as successive singleton landmarks refine them.
    single = [tuple(min(d[x][v], d[y][v]) for x,y in edges) for v in range(n)]
    def refinement(groups, scores):
        children = []
        for group in groups:
            buckets = {}
            for e in group:
                buckets.setdefault(scores[e], []).append(e)
            children.extend(b for b in buckets.values() if len(b)>1)
        return children
    initial = [list(range(len(edges)))] if len(edges)>1 else []
    def basis_of_size(start, remaining, groups):
        if not groups:
            return ()
        if remaining == 0:
            return None
        for i in range(start, n-remaining+1):
            after = refinement(groups, single[i])
            suffix = basis_of_size(i+1,remaining-1,after)
            if suffix is not None:
                return (i, *suffix)
        return None
    for k in range(n+1):
        witness=basis_of_size(0,k,initial)
        if witness is not None:
            break
    dim=len(witness)
    if 2<=dim<=3:
        return dim,None,None,witness
    if n<=11 and not individual_partitions:
        for cells in range(1,min(n,3)+1):
            parts=partition_by_balls(n,edges,d,cells)
            if parts is not None:return dim,cells,parts,witness
        return dim,4,None,witness
    adj=neighbors(n,edges)
    @cache
    def block_signature(block):
        dist=bfs(adj,block)
        return tuple(min(dist[x],dist[y]) for x,y in edges)
    for cells in range(1,min(n,3)+1):
        for parts in colorings(n,cells):
            signatures=zip(*(block_signature(part) for part in parts))
            if len(set(signatures))==len(edges):
                return dim,cells,parts,witness
    return dim,4,None,witness

def fork_tree(q):
    edges=[(v,v+1) for v in range(2*q)]
    for i in range(q):
        a=2*q+1+3*i
        edges.extend([(2*i+1,a),(a,a+1),(a,a+2)])
    return 5*q+1,tuple(sorted(edges))

def fork_certificate(q):
    n,edges=fork_tree(q)
    centers=[2*q+1+3*i for i in range(q)]
    a=frozenset(range(1,2*q+1)) | {x+2 for x in centers}
    b=frozenset(centers) | {x+1 for x in centers}
    blocks=(a,b,{0})
    landmarks=tuple(x+1 for x in centers)
    assert set.union(*(set(p) for p in blocks))==set(range(n))
    assert sum(map(len,blocks))==n and all(blocks)
    adj=neighbors(n,edges)
    def measured_by_bfs(blocks):
        cols=[bfs(adj,part) for part in blocks]
        return tuple(tuple(min(col[x],col[y]) for col in cols) for x,y in edges)
    def measured_by_floyd(blocks):
        d=floyd(n,edges)
        return tuple(tuple(min(min(d[v][x],d[v][y]) for v in part) for part in blocks) for x,y in edges)
    for senses in (blocks,[(v,) for v in landmarks]):
        sig=measured_by_bfs(senses)
        assert sig==measured_by_floyd(senses) and len(set(sig))==len(edges)
    all_singleton_scores=measured_by_bfs([(v,) for v in range(n)])
    for a0 in centers:
        arms={a0+1,a0+2}
        assert tuple(adj[a0+1])==tuple(adj[a0+2])==(a0,)
        # For this pair only the two endpoints can distinguish the two pendant edges.
        ia=edges.index((a0,a0+1))
        ib=edges.index((a0,a0+2))
        assert {v for v in range(n) if all_singleton_scores[ia][v]!=all_singleton_scores[ib][v]}==arms
    return dict(q=q,n=n,m=len(edges),max_degree=max(map(len,adj)),
                three_cell_signatures=len(edges),separating_landmarks=len(landmarks),
                disjoint_necessary_pairs=q)

def verdict(dim,part):
    return part==3 and (dim<2 or dim>3)

