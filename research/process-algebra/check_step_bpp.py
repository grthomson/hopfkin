"""Checks for STEP-BPP.md. Two independent computations of counted step sequences:
 (A) unfold a BPP into labelled rooted forests (grafting equation), enumerate steps on named events;
 (B) polynomial operators L_mu on configurations, then set nonterminals to 0.
Then runs the ideal-chain decision procedure on small examples, and finds the forest relation in degree 4."""
import itertools, sys
from collections import Counter, defaultdict
from fractions import Fraction

# --- forests: sorted tuple of trees; tree=(label, forest)
def mulF(p,q,n):
    r=Counter()
    for f,c in p.items():
        for g,d in q.items():
            if size(f)+size(g)<=n: r[tuple(sorted(f+g))]+=c*d
    return r
def size(f): return sum(1+size(t[1]) for t in f)
def unfold(rules,n):
    """rules: X -> list of (coef,a,[nonterminals]); solve X = sum c B_a(prod) up to degree n"""
    sol={X:Counter() for X in rules}
    for _ in range(n):
        new={}
        for X,rs in rules.items():
            r=Counter()
            for c,a,al in rs:
                p=Counter({():1})
                for Y in al: p=mulF(p,sol[Y],n-1)
                for f,d in p.items(): r[((a,f),)]+=c*d
            new[X]=r
        sol=new
    return sol
def events(f):
    ev=[]
    def go(f,par):
        for a,g in f:
            i=len(ev); ev.append((a,par)); go(g,i)
    go(f,None); return ev
def stepcounts(f):
    ev=events(f); out=Counter()
    def go(done,w):
        if len(done)==len(ev): out[w]+=1; return
        en=[i for i,(a,p) in enumerate(ev) if i not in done and (p is None or p in done)]
        for k in range(1,len(en)+1):
            for S in itertools.combinations(en,k):
                go(done|set(S), w+(tuple(sorted(ev[i][0] for i in S)),))
    go(frozenset(),()); return out
# --- polynomial side: polynomials are dicts exponent-tuple -> Fraction; monomial order: (degree, lex)
def padd(p,q,c=1):
    r=dict(p)
    for m,d in q.items():
        r[m]=r.get(m,0)+c*d
        if r[m]==0: del r[m]
    return r
def pmul(p,q):
    r={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(map(sum,zip(m,n))); r[k]=r.get(k,0)+c*d
    return {m:c for m,c in r.items() if c}
def key(m): return (sum(m),m)
def lm(p): return max(p,key=key)
def div(m,n): return all(x<=y for x,y in zip(m,n))      # m | n
def shift(p,m,c): return {tuple(map(sum,zip(k,m))):c*d for k,d in p.items()}
def reduce(p,G):
    p=dict(p); r={}
    while p:
        m=lm(p)
        for g in G:
            h=lm(g)
            if div(h,m):
                p=padd(p,shift(g,tuple(x-y for x,y in zip(m,h)),p[m]/g[h]),-1); break
        else: r[m]=p.pop(m)
    return r
def groebner(F):
    G=[]
    for f in F:
        f=reduce(f,G)
        if f: G.append(f)
    P=list(itertools.combinations(range(len(G)),2))
    while P:
        i,j=P.pop(0); f,g=G[i],G[j]; a,b=lm(f),lm(g); l=tuple(map(max,zip(a,b)))
        if l==tuple(map(sum,zip(a,b))): continue
        s=padd(shift(f,tuple(x-y for x,y in zip(l,a)),1/Fraction(f[a])),shift(g,tuple(x-y for x,y in zip(l,b)),1/Fraction(g[b])),-1)
        s=reduce(s,G)
        if s: P+=[(k,len(G)) for k in range(len(G))]; G.append(s)
    return G
class BPP:
    def __init__(s,rules):
        s.names=list(rules); s.acts=sorted({a for rs in rules.values() for _,a,_ in rs}); n,k=len(s.names),len(s.acts)
        s.n=n; s.zero=(0,)*n
        e=lambda i:tuple(int(j==i) for j in range(n))
        s.v={X:{e(i):Fraction(1)} for i,X in enumerate(s.names)}
        s.phi=[]                                   # image of each nonterminal, in variables N + t
        for i,X in enumerate(s.names):
            p={e(i)+(0,)*k:Fraction(1)}
            for c,a,al in rules[X]:
                m=tuple(al.count(Y) for Y in s.names)+tuple(int(b==a) for b in s.acts); p=padd(p,{m:Fraction(c)})
            s.phi.append(p)
    def L(s,F):
        tot={}
        for m,c in F.items():
            p={(0,)*(s.n+len(s.acts)):c}
            for i,j in enumerate(m):
                for _ in range(j): p=pmul(p,s.phi[i])
            tot=padd(tot,p)
        r={}
        for m,c in tot.items():
            if sum(m[s.n:]): r.setdefault(tuple(a for a,j in zip(s.acts,m[s.n:]) for _ in range(j)),{})[m[:s.n]]=c
        return r
    def ev(s,F): return F.get(s.zero,0)
    def counts(s,F,n):
        out={}
        def go(F,w,k):
            if s.ev(F): out[w]=s.ev(F)
            for mu,G in s.L(F).items():
                if len(mu)<=k: go(G,w+(mu,),k-len(mu))
        go(F,(),n); return out
    def decide(s,F,cap=8):
        """zeroness of all counted step sequences; returns (verdict, stage)"""
        gens=[F]; new=[F]; G=groebner(gens)
        for n in range(cap):
            if any(s.ev(g) for g in new): return False,n
            nxt=[h for g in new for h in s.L(g).values() if reduce(h,G)]
            if not nxt: return True,n
            gens+=nxt; new=nxt; G=groebner(gens)
        return None,cap

def compare(rules,X,n):
    sol=unfold(rules,n)[X]; A=Counter()
    for f,c in sol.items():
        for w,k in stepcounts(f).items(): A[w]+=c*k
    b=BPP(rules); B=b.counts(b.v[X],n)
    A={w:c for w,c in A.items() if c}
    assert A=={w:int(c) for w,c in B.items()},(X,n); return len(A)
R1={'X':[(1,'a',['X','Y']),(1,'b',[])],'Y':[(2,'a',['Y']),(1,'b',['X','X']),(1,'a',[])]}
R2={'X':[(1,'a',['X','X']),(1,'a',[])]}
R3={'X':[(1,'a',['Y','Y']),(1,'b',['X'])],'Y':[(1,'b',['Y']),(1,'a',[])]}
for i,(R,n) in enumerate([(R1,4),(R2,6),(R3,5)],1):
    print('unfolding = operators, system',i,'degree <=',n,':',[ (X,compare(R,X,n)) for X in R],'words')

# decision procedure
E1={'P':[(1,'a',['B']),(1,'b',['A'])],'A':[(1,'a',[])],'B':[(1,'b',[])]}
b=BPP(E1); v=b.v
print('a||b vs a.b+b.a steps equal?',b.decide(padd(pmul(v['A'],v['B']),v['P'],-1)))
# same behaviour with different grammars: X = aX||X.. against a renamed/split copy with Y1+Y2
E2={'X':[(1,'a',['X','X']),(1,'a',[])],
    'U':[(1,'a',['U','U']),(2,'a',['U','V']),(1,'a',['V','V'])],'V':[(1,'a',[])]}
b=BPP(E2); v=b.v
print('X vs U+V equal?',b.decide(padd(padd(v['X'],v['U'],-1),v['V'],-1)))
print('X vs U   equal?',b.decide(padd(v['X'],v['U'],-1)))

# relation between one-label forests with 4 events
def forests(n):
    if n==0: return {()}
    r=set()
    for k in range(1,n+1):
        for g in forests(k-1):
            for h in forests(n-k): r.add(tuple(sorted(((('a',g)),)+h)))
    return r
for n in range(1,5):
    fs=sorted(forests(n)); sc=[stepcounts(f) for f in fs]; ws=sorted({w for s in sc for w in s})
    # row-reduce [M | I] to get rank and left kernel
    N=len(fs); A=[[Fraction(x[w]) for w in ws]+[Fraction(int(i==j)) for j in range(N)] for i,x in enumerate(sc)]; r=0
    for c in range(len(ws)):
        p=next((i for i in range(r,N) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(N):
            if i!=r and A[i][c]:
                q=A[i][c]/A[r][c]; A[i]=[x-q*y for x,y in zip(A[i],A[r])]
        r+=1
    print('n',n,'forests',N,'rank',r)
    for row in A[r:]:
        k=row[len(ws):]; d=next(x for x in k if x); print([(str(x/d),f) for x,f in zip(k,fs) if x])

# causal equality (thm:causal): kernel of the unfolding = ideal of the largest space of linear relations closed under one step
E3={'X':[(1,'a',['Y','Y']),(1,'b',[])],'Y':[(1,'a',['X','Y']),(1,'b',[])]}
s3=unfold(E3,7); print('X=a.YY+b, Y=a.XY+b: same causal trees up to size 7?',s3['X']==s3['Y'],[sum(c for f,c in s3['X'].items() if size(f)==n) for n in range(1,8)])
E4={'X':[(1,'a',['Y','Y']),(1,'b',[])],'Y':[(1,'a',['X','Y']),(1,'b',[]),(1,'a',[])]}
s4=unfold(E4,3); print('perturbed copy equal?',s4['X']==s4['Y'])
