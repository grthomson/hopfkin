"""Counted synchronous rounds: Psi(P) = sum over step runs of P of M_(sizes of the steps).
1. Psi separates rooted forests (one label, n <= 9; two labels, n <= 5).
2. Trees: every composition starts with 1. Greedy (lexicographically greatest) composition has coefficient 1.
3. Rank on forests: random mixtures of forests are NOT determined with one label once n >= 4.
4. Series-parallel orders in general: first size at which two have the same Psi."""
from itertools import combinations, combinations_with_replacement as cwr
from functools import lru_cache
from collections import Counter
from fractions import Fraction
@lru_cache(None)
def forests(n, m, labs):            # multisets of trees with n nodes in all, each of size <= m
    if n == 0: return ((),)
    out=[]
    for k in range(min(n,m),0,-1):
        for c in range(1,n//k+1):
            for ts in cwr(trees(k,labs),c):
                for rest in forests(n-c*k,k-1,labs): out.append(tuple(sorted(ts+rest)))
    return tuple(out)
@lru_cache(None)
def trees(n, labs): return tuple((a,f) for a in range(labs) for f in forests(n-1,n-1,labs))
@lru_cache(None)
def psi(F):                          # F: forest, roots minimal (prefix and parallel)
    if not F: return {():1}
    out=Counter()
    for r in range(1,len(F)+1):
        for S in combinations(range(len(F)),r):
            step=tuple(sorted(F[i][0] for i in S))
            G=tuple(sorted([F[i] for i in range(len(F)) if i not in S]+[t for i in S for t in F[i][1]]))
            for w,c in psi(G).items(): out[(step,)+w]+=c
    return dict(out)
def rank(rows):
    p=(1<<61)-1; cols={}; piv={}; r=0
    for row in rows:
        v={cols.setdefault(k,len(cols)):c%p for k,c in row.items()}
        while v:
            k=min(v)
            if k not in piv:
                inv=pow(v[k],-1,p); piv[k]={i:x*inv%p for i,x in v.items()}; r+=1; break
            q=v[k]
            for i,x in piv[k].items():
                y=(v.get(i,0)-q*x)%p
                if y: v[i]=y
                else: v.pop(i,None)
    return r
for labs,N in ((1,9),(2,5)):
    for n in range(1,N+1):
        fs=forests(n,n,labs); ps=[psi(f) for f in fs]
        distinct=len({tuple(sorted(p.items())) for p in ps})
        tree=all(all(len(w[0])==1 for w in psi((t,))) for t in trees(n,labs))
        greedy=all(p[max(p,key=lambda w:[(len(s),s) for s in w])]==1 for p in ps)
        rk=rank(ps) if n<=7 else '-'
        print(f'labels {labs} n={n}: forests {len(fs)}, distinct Psi {distinct}, trees start with single {tree}, greedy coeff 1 {greedy}, rank {rk}')
        assert distinct==len(fs) and tree and greedy
# series-parallel orders, one label, as canonical nested terms
@lru_cache(None)
def sp(n):
    if n==1: return (('x',),)
    return ser(n)+par(n)
@lru_cache(None)
def ser(n):   # lists of >=2 non-series factors
    out=[]
    def go(left,acc):
        if left==0:
            if len(acc)>1: out.append((';',)+tuple(acc))
            return
        for k in range(1,left+1):
            if k==n: continue
            for t in (sp(1) if k==1 else par(k)): go(left-k,acc+[t])
    go(n,[]); return tuple(out)
@lru_cache(None)
def par(n):
    out=set()
    def go(left,mx,acc):
        if left==0:
            if len(acc)>1: out.add(('|',)+tuple(sorted(acc)))
            return
        for k in range(min(left,mx),0,-1):
            if k==n: continue
            for t in (sp(1) if k==1 else ser(k)): go(left-k,k,acc+[t])
    go(n,n,[]); return tuple(sorted(out))
def order(t):
    if t==('x',): return 1,[]
    n=0; rel=[]; prev=[]
    for s in t[1:]:
        m,r=order(s); new=list(range(n,n+m)); rel+=[(a+n,b+n) for a,b in r]
        if t[0]==';': rel+=[(a,b) for a in range(n) for b in new]
        n+=m
    return n,rel
def psiP(t):
    n,rel=order(t); pred=[0]*n
    for a,b in rel: pred[b]|=1<<a
    @lru_cache(None)
    def go(D):
        if D==(1<<n)-1: return {():1}
        mn=[i for i in range(n) if not D>>i&1 and pred[i]&~D==0]; out=Counter()
        for r in range(1,len(mn)+1):
            for S in combinations(mn,r):
                for w,c in go(D|sum(1<<i for i in S)).items(): out[(r,)+w]+=c
        return dict(out)
    return go(0)
for n in range(1,7):
    ts=sp(n); d=Counter(tuple(sorted(psiP(t).items())) for t in ts)
    print(f'series-parallel n={n}: {len(ts)}, distinct Psi {len(d)}')
