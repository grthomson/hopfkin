"""Card 01. Exact. (1) set-level masking among single programs; (2) counted cancellation as a rank identity;
(3) an observer that is not closed under ; and does get masked."""
import sys,itertools,time
from collections import Counter
sys.path.insert(0,r"C:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from functools import lru_cache
t0=time.time()
@lru_cache(None)
def logs(P):
    n=ps.size(P)
    if n==0: return Counter({'':1})
    c=Counter(); tgt={b for a,b in P[1]}
    for v in range(n):
        if v not in tgt:
            for w,k in logs(ps.restrict(P,[u for u in range(n) if u!=v])).items(): c[P[0][v]+w]+=k
    return c
def ext(P,Q):
    n=ps.size(P)
    if sorted(P[0])!=sorted(Q[0]): return 0
    qs=set(Q[1])
    return sum(all(P[0][i]==Q[0][f[i]] for i in range(n)) and all((f[a],f[b]) in qs for a,b in P[1])
               for f in itertools.permutations(range(n)))
MOD=(1<<31)-1
def rank(rows):
    rows=[[x%MOD for x in r] for r in rows]; r=0
    if not rows: return 0
    for c in range(len(rows[0])):
        p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]; inv=pow(rows[r][c],-1,MOD); rows[r]=[x*inv%MOD for x in rows[r]]
        for i in range(r+1,len(rows)):
            f=rows[i][c]
            if f: rows[i]=[(x-f*y)%MOD for x,y in zip(rows[i],rows[r])]
        r+=1
        if r==len(rows): break
    return r
print("(1) single programs over {a,b}: sets of logs differ, but agree after adding R")
found=0;pairs=0
for n in (2,3,4):
    S=ps.all_posets(n,'ab')
    for m in (1,2,3):
        if n+m>6: continue
        for R in ps.all_posets(m,'ab'):
            by={}
            for P in S: by.setdefault(frozenset(logs(ps.par(P,R)) if n+m<=5 else [0]),[]).append(P) if n+m<=5 else None
            for g in by.values():
                sets={frozenset(logs(P)) for P in g}
                pairs+=1
                if len(sets)>1:
                    found+=1
                    if found<=6: print("  masked n=%d R=%s"%(n,R),g[:3])
print("  set-level maskings:",found,"classes",pairs, "%.1fs"%(time.time()-t0))
print("(2) rank of tests on {P} against rank of tests on {P||R}")
def visible(progs,cls,n,L):
    T=[Q for Q in ps.all_posets(n,L) if cls(Q)]
    return rank([[ext(P,Q) for Q in T] for P in progs])
bad=0;cnt=0
for L,cases in (('a',[(1,1),(2,1),(2,2),(3,1),(3,2),(4,1)]),('ab',[(1,1),(2,1),(1,2),(2,2),(3,1)])):
    for name,cls in (('chain',ps.is_chain),('weak',ps.is_weak),('interval',ps.is_interval)):
        for n,m in cases:
            S=ps.all_posets(n,L); r0=visible(S,cls,n,L)
            for R in ps.all_posets(m,L):
                r1=visible([ps.par(P,R) for P in S],cls,n+m,L); cnt+=1
                if r1!=r0: bad+=1; print("  FAIL",name,n,m,R,r0,r1)
print("  instances",cnt,"failures",bad,"%.1fs"%(time.time()-t0))
print("(3) observer whose log may contain at most one b (hereditary, not closed under ;)")
lim=lambda P:{w:k for w,k in logs(P).items() if w.count('b')<=1}
ab,ba,b=ps.mk('ab',[(0,1)]),ps.mk('ba',[(0,1)]),ps.mk('b')
print("  a;b vs b;a:",lim(ab),lim(ba)," with R=b:",lim(ps.par(ab,b)),lim(ps.par(ba,b)))
print("(4) set-level masking for choices of programs, one size: antichains a^i|b^(3-i), i in {0,1,3} / {0,3}, R: i in 0..3")
A=lambda i,n=3:ps.mk('a'*i+'b'*(n-i))
U=lambda X:frozenset(w for P in X for w in logs(P))
X=[A(i) for i in(0,1,3)];Y=[A(i) for i in(0,3)];Z=[A(i) for i in range(4)]
print("  alone equal:",U(X)==U(Y)," under load equal:",U([ps.par(p,r) for p in X for r in Z])==U([ps.par(p,r) for p in Y for r in Z]))
print("total %.1fs"%(time.time()-t0))
print("(5) smallest choice example: X = a|a or b|b; Y = X or a|b; background a or b")
X=[A(2,2),A(0,2)];Y=X+[A(1,2)];Z=[A(1,1),A(0,1)]
load=lambda P:U([ps.par(p,r) for p in P for r in Z])
cl=lambda P:sum((logs(ps.par(p,r)) for p in P for r in Z),Counter())
print("  sets alone equal:",U(X)==U(Y)," sets under load equal:",load(X)==load(Y)," counts under load equal:",cl(X)==cl(Y))
