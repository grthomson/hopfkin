"""Card 03. Exact rank mod 2^31-1. Is N, on four distinct task names, a signed mixture of fork-join programs on those names
under counted ST observation (tests = labelled interval orders)?"""
import sys,itertools
sys.path.insert(0,r"C:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-3/checks")
sys.path.insert(0,r"C:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
M=(1<<31)-1
def rank(rows):
    rows=[[x%M for x in r] for r in rows];r=0
    for c in range(len(rows[0])):
        p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r];inv=pow(rows[r][c],-1,M);rows[r]=[x*inv%M for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]:
                f=rows[i][c];rows[i]=[(x-f*y)%M for x,y in zip(rows[i],rows[r])]
        r+=1
    return r
def named(P): return [frozenset((f[a],f[b]) for a,b in P[1]) for f in itertools.permutations(range(4))]
allp=sorted({q for P in ps.all_posets(4) for q in named(P)},key=sorted)
sp={q for P in ps.all_posets(4) if ps.is_sp(P) for q in named(P)}
iv=[q for q in allp if ps.is_interval(ps.mk('aaaa',q))]
v=lambda P:[int(P<=Q) for Q in iv]
S=[v(q) for q in sp]; r=rank(S)
N=frozenset({(0,2),(1,2),(1,3)});Np=frozenset({(0,2),(1,3),(0,3)})
print("named orders",len(allp),"fork-join",len(sp),"interval",len(iv),"rank of fork-join",r)
print("N in span:",rank(S+[v(N)])==r," N+N' in span:",rank(S+[[x+y for x,y in zip(v(N),v(Np))]])==r)
