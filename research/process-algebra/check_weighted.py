"""Bounded checks for REPORT.md, Theorems 1-3. Standard library only."""
import itertools, random, time
from math import factorial
from functools import lru_cache
random.seed(1); M=(1<<61)-1
def rank(rows):
    piv={}
    for r in rows:
        r=[x%M for x in r]
        for c in sorted(piv):
            if r[c]:
                f=r[c]; r=[(x-f*y)%M for x,y in zip(r,piv[c])]
        c=next((i for i,x in enumerate(r) if x),None)
        if c is None: continue
        inv=pow(r[c],M-2,M); r=[x*inv%M for x in r]
        for d in piv:
            if piv[d][c]:
                f=piv[d][c]; piv[d]=[(x-f*y)%M for x,y in zip(piv[d],r)]
        piv[c]=r
    return len(piv)
def rel(t):   # strict order of a term
    if t[0]=='e': return frozenset(),frozenset([t[1]])
    r,s=rel(t[1]); r2,s2=rel(t[2])
    x=r|r2
    if t[0]==';': x|=frozenset((a,b) for a in s for b in s2)
    return x,s|s2
def terms(E):
    E=tuple(E)
    if len(E)==1: return {rel(('e',E[0]))[0]:('e',E[0])}
    out={}
    for k in range(1,len(E)):
        for S in itertools.combinations(E,k):
            T=tuple(e for e in E if e not in S)
            for p in terms(S).values():
                for q in terms(T).values():
                    for op in ';|':
                        t=(op,p,q); out.setdefault(rel(t)[0],t)
    return out
def coef(R,words,w):
    """coefficient of w in the evaluation of the order R at e -> words[e]"""
    n=len(words); pre=[[a for a,b in R if b==e] for e in range(n)]
    cur={(0,)*n:1}
    for ch in w:
        nx={}
        for s,c in cur.items():
            for e in range(n):
                if s[e]<len(words[e]) and words[e][s[e]]==ch and (s[e] or all(s[d]==len(words[d]) for d in pre[e])):
                    u=s[:e]+(s[e]+1,)+s[e+1:]; nx[u]=nx.get(u,0)+c
        cur=nx
        if not cur: return 0
    return cur.get(tuple(map(len,words)),0)
def sts(n):
    def go(seq,st,fi):
        if len(seq)==2*n: yield tuple(seq); return
        for e in range(n):
            if e not in st: yield from go(seq+[(e,0)],st|{e},fi)
            elif e not in fi: yield from go(seq+[(e,1)],st,fi|{e})
    yield from go([],frozenset(),frozenset())
t0=time.time()
# Theorem 1: two letters
for n in (1,2,3,4):
    P=list(terms(range(n))); S=list(sts(n)); rows=[]
    bad=0; tested=0
    for sg in S:
        pos={x:i+1 for i,x in enumerate(sg)}
        ind=[int(all(pos[a,1]<pos[b,0] for a,b in R)) for R in P]
        if n<4 or random.random()<.06:
            words=['a'*pos[e,0]+'b'+'a'*pos[e,1]+'b' for e in range(n)]
            w=''.join('a'*k+'b' for k in range(1,2*n+1))
            for R,i in zip(P,ind):
                tested+=1; bad+= coef(R,words,w)!=i
        rows.append(ind)
    rk=rank([list(c) for c in zip(*rows)])
    print(f"T1 n={n}: sp orders {len(P)}, ST-runs {len(S)}, coefficient tests {tested}, failures {bad}, rank {rk}",round(time.time()-t0,1),flush=True)
# Theorem 2: one letter; canonical cotrees with commutative ';'
def cot(t):
    if t[0]=='e': return t
    ch=[]
    for u in t[1:]:
        c=cot(u); ch+= list(c[1]) if c[0]==t[0] else [c]
    return (t[0],frozenset(ch))
def size(c,p): return p[c[1]] if c[0]=='e' else sum(size(x,p) for x in c[1])
def F(c,p):
    if c[0]=='e': return 1
    v=1
    for x in c[1]: v*=F(x,p)
    if c[0]=='|':
        v*=factorial(size(c,p))
        for x in c[1]: v//=factorial(size(x,p))
    return v
for n in (2,3,4):
    C=list({cot(t) for t in terms(range(n)).values()})
    pts=[[random.randrange(1,25) for _ in range(n)] for _ in range(len(C)+10)]
    print(f"T2 n={n}: cotrees {len(C)}, rank {rank([[F(c,p) for p in pts] for c in C])}",round(time.time()-t0,1),flush=True)
# brute check of F against the actual shuffle count
ok=all(coef(R,['a'*k for k in p],'a'*sum(p))==F(cot(t),p) for R,t in terms(range(3)).items() for p in [(1,2,3),(2,2,1),(3,1,2)])
print("T2 formula against direct count:",ok)
# Theorem 3: prefix and shuffle
@lru_cache(None)
def shw(u,v):
    if not u: return {v:1}
    if not v: return {u:1}
    d={}
    for w,c in shw(u[1:],v).items(): d[u[0]+w]=d.get(u[0]+w,0)+c
    for w,c in shw(u,v[1:]).items(): d[v[0]+w]=d.get(v[0]+w,0)+c
    return d
def sh(p,q,L):
    d={}
    for u,c in p.items():
        for v,k in q.items():
            if len(u)+len(v)<=L:
                for w,m in shw(u,v).items(): d[w]=(d.get(w,0)+c*k*m)%M
    return d
def pre(a,p,L): return {a+w:c for w,c in p.items() if len(w)<L}
def add(p,q):
    d=dict(p)
    for w,c in q.items(): d[w]=(d.get(w,0)+c)%M
    return {w:c for w,c in d.items() if c}
def allw(A,L): return [''.join(w) for k in range(L+1) for w in itertools.product(A,repeat=k)]
for A,L,reps,kmax in (('a',9,12,3),('ab',6,3,2)):
    W=allw(A,L); vecs={}
    for r in range(reps):
        x={w:random.randrange(M) for w in allw(A,L if A=='a' else 4)}; y={w:random.randrange(M) for w in x}
        for a in A:
            for b in A:
                l=sh(pre(a,x,L),pre(b,y,L),L)
                rr=add(pre(a,sh(x,pre(b,y,L),L),L),pre(b,sh(pre(a,x,L),y,L),L))
                assert add(l,{})==rr
        mon={():{'':1},('x',):x,('y',):y,('x','y'):sh(x,y,L)}
        for k in range(kmax+1):
            for ls in itertools.product(A,repeat=k):
                for sx in range(k+1):
                    for sy in range(k+1):
                        v={'':1}
                        for i in range(k,-1,-1):
                            m=mon[tuple(c for c,s in(('x',sx),('y',sy)) if s==i)]
                            v=sh(m,v,L)
                            if i: v=pre(ls[i-1],v,L)
                        vecs.setdefault((ls,sx,sy),[]).extend(v.get(w,0) for w in W)
    print(f"T3 |A|={len(A)}: law holds; normal forms bilinear in x,y with <= {kmax} prefixes: {len(vecs)}, rank {rank(list(vecs.values()))}",round(time.time()-t0,1),flush=True)
# failure of unique decomposition with choice: polynomials in commuting a,b, coefficient lists
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
print("decomposition example:",mul([1,1],[1,0,1,0,1])==mul([1,1,1],[1,0,0,1])==[1]*6)
