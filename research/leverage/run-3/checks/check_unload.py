"""Card 01: exact test of `unload`, and strict monotonicity of the greatest shuffle. Imports check_mask helpers by copy."""
import sys,itertools,time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
sys.path.insert(0,r"C:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
t0=time.time()
@lru_cache(None)
def sh(u,v):
    if not u or not v: return Counter({u+v:1})
    c=Counter()
    for w,k in sh(u[1:],v).items(): c[u[0]+w]+=k
    for w,k in sh(u,v[1:]).items(): c[v[0]+w]+=k
    return c
@lru_cache(None)
def logs(P):
    n=ps.size(P)
    if n==0: return Counter({'':1})
    c=Counter(); tgt={b for a,b in P[1]}
    for v in range(n):
        if v not in tgt:
            for w,k in logs(ps.restrict(P,[u for u in range(n) if u!=v])).items(): c[P[0][v]+w]+=k
    return c
def without(t,v):
    out=set()
    for S in itertools.combinations(range(len(t)),len(v)):
        if ''.join(t[i] for i in S)==v: out.add(''.join(t[i] for i in range(len(t)) if i not in S))
    return out
def unload(r,h):
    h={w:Fraction(k) for w,k in h.items() if k}; p={}; v=max(r)
    while h:
        t=max(h); us=[u for u in without(t,v) if max(sh(u,v))==t]
        assert len(us)==1
        u=us[0]; c=h[t]/(sh(u,v)[t]*r[v]); p[u]=c
        for x,k in r.items():
            for w,m in sh(u,x).items():
                h[w]=h.get(w,0)-c*k*m
                if h[w]==0: del h[w]
    return p
bad=n1=0
for n in range(0,6):
    for m in range(1,5):
        W=sorted(map(''.join,itertools.product('abc' if n+m<=6 else 'ab',repeat=n)))
        for v in map(''.join,itertools.product('abc' if n+m<=6 else 'ab',repeat=m)):
            g=[max(sh(u,v)) for u in W]; n1+=1
            bad+=any(x>=y for x,y in zip(g,g[1:]))
print("monotone greatest shuffle: words v tested",n1,"failures",bad)
bad=n2=0
for n in (1,2,3,4):
    for m in (1,2,3):
        if n+m>6: continue
        for P in ps.all_posets(n,'ab'):
            for R in ps.all_posets(m,'ab'):
                n2+=1; bad+= unload(logs(R),logs(ps.par(P,R)))!=dict(logs(P))
print("unload: pairs (P,R)",n2,"failures",bad)
V=ps.mk('aab',[(0,2),(1,2)]);N=ps.mk('aabb',[(0,2),(1,2),(1,3)]);R=ps.mk('ab',[(0,1)])
print("fork-join a|a;b under load a;b:",dict(logs(ps.par(V,R)))," -> ",{k:int(v) for k,v in unload(logs(R),logs(ps.par(V,R))).items()})
print("total %.1fs"%(time.time()-t0))
