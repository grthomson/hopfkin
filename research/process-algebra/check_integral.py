# Look for I: H_n -> H_{n+1} on finite posets with I(1)=point, cocycle  D I = I x 1 + (id x I) D,  and integration by parts.
import itertools
from fractions import Fraction as Fr
from collections import defaultdict
def canon(n,rel): return min(tuple(sorted((p[a],p[b]) for a,b in rel)) for p in itertools.permutations(range(n)))
memo={}
def C(n,rel):
    k=(n,frozenset(rel))
    if k not in memo: memo[k]=(n,canon(n,rel))
    return memo[k]
def posets(n):
    S=set(); pr=[(i,j) for i in range(n) for j in range(i+1,n)]
    for m in range(1<<len(pr)):
        r={pr[i] for i in range(len(pr)) if m>>i&1}
        if all((a,d) in r for a,b in r for c,d in r if b==c): S.add(C(n,r))
    return sorted(S)
def par(P,Q): return C(P[0]+Q[0],set(P[1])|{(a+P[0],b+P[0]) for a,b in Q[1]})
def restr(P,S):
    ix={x:i for i,x in enumerate(sorted(S))}; return C(len(S),{(ix[a],ix[b]) for a,b in P[1] if a in ix and b in ix})
def delta(P):
    out=defaultdict(int); n=P[0]
    for m in range(1<<n):
        D={i for i in range(n) if m>>i&1}
        if all(a in D for a,b in P[1] if b in D): out[restr(P,D),restr(P,set(range(n))-D)]+=1
    return out
N=4; B={n:posets(n) for n in range(N+1)}; print('posets',[len(B[n]) for n in B])
one=B[0][0]; I={one:{B[1][0]:Fr(1)}}
def mul(x,y):
    r=defaultdict(Fr)
    for p,c in x.items():
        for q,d in y.items(): r[par(p,q)]+=c*d
    return r
def solve(rows,nv):
    piv={}
    for r,b in rows:
        r=dict(r)
        while r:
            v=min(r)
            if v in piv:
                c=r[v]; pr,pb=piv[v]
                for k,x in pr.items():
                    r[k]=r.get(k,0)-c*x
                    if r[k]==0: del r[k]
                b-=c*pb
            else:
                c=r[v]; piv[v]=({k:x/c for k,x in r.items()},b/c); break
        else:
            if b!=0: return None,0
    x={}
    for v in sorted(range(nv),reverse=True):
        x[v]=piv[v][1]-sum(c*x[k] for k,c in piv[v][0].items() if k!=v) if v in piv else Fr(0)
    return x,nv-len(piv)
for n in range(1,N):
    var={(P,Q):i for i,(P,Q) in enumerate(itertools.product(B[n],B[n+1]))}; rows=[]
    for P in B[n]:
        eq=defaultdict(lambda:[defaultdict(Fr),Fr(0)])
        for Q in B[n+1]:
            for t,c in delta(Q).items(): 
                if t!=(Q,one) and t!=(one,Q): eq[t][0][var[P,Q]]+=c
        for (x,y),c in delta(P).items():
            if x!=one:
                for q,d in I[y].items(): eq[x,q][1]+=c*d
        rows+=[({k:v for k,v in l.items() if v},b) for l,b in eq.values()]
    for p in range(n):
        q=n-1-p
        for P in B[p]:
            for Q in B[q]:
                lhs=mul(I[P],I[Q]); arg=mul({P:1},I[Q])
                for k,v in mul(I[P],{Q:1}).items(): arg[k]+=v
                for R in B[n+1]: rows.append(({var[A,R]:c for A,c in arg.items() if c},lhs.get(R,Fr(0))))
    x,free=solve(rows,len(var)); print('degree',n,'solvable' if x else 'NOT solvable','free parameters',free)
    if not x: break
    for P in B[n]: I[P]={Q:x[var[P,Q]] for Q in B[n+1] if x[var[P,Q]]}
    if n<3:
        for P in B[n]: print('  I',P,'=',{q[1] or 'antichain':str(c) for q,c in I[P].items()})
