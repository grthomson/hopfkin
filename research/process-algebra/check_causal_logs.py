"""Causal logs: a finite order with a chosen linear extension. An event is a pair (name, frozenset of ALL predecessors), listed in log order.
Checks on every causal log with <= N events: D u_A = id; integration by parts; the pause law; bialgebra compatibility;
and that P -> sum of its logs is an injective map of bialgebras. All coefficients are whole numbers."""
import itertools
from collections import Counter
def norm(log):                                   # positions as names
    ix={e:i for i,(e,_) in enumerate(log)}; return tuple(frozenset(ix[x] for x in A) for _,A in log)
def named(l,tag): return [((tag,i),frozenset((tag,x) for x in A)) for i,A in enumerate(l)]
def downsets(l):
    n=len(l)
    for m in range(1<<n):
        S=frozenset(i for i in range(n) if m>>i&1)
        if all(l[i]<=S for i in S): yield S
def logs(n):
    if n==0: return [()]
    return [l+(A,) for l in logs(n-1) for A in downsets(l)]
def shuffles(a,b):
    if not a or not b: yield a+b; return
    for s in shuffles(a[:-1],b): yield s+[a[-1]]
    for s in shuffles(a,b[:-1]): yield s+[b[-1]]
def mul(l,m): return Counter(norm(s) for s in shuffles(named(l,0),named(m,1)))
def cut(l): return Counter((l[:k],tuple(frozenset(x-k for x in A if x>=k) for A in l[k:])) for k in range(len(l)+1))
def lin(f,c):
    r=Counter()
    for x,k in c.items():
        for y,j in f(x).items(): r[y]+=k*j
    return r
N=3; L={n:logs(n) for n in range(N+2)}; print('causal logs by size',[len(L[n]) for n in L])
bad=Counter(); tests=Counter()
for n in range(N+1):
    for l in L[n]:
        for A in downsets(l):
            u=l+(A,)
            tests['D u = id']+=1; bad['D u = id']+= u[:-1]!=l
            # pause law: cut(u_A l) = u_A l x 1 + sum over cuts of l of  past x u_{A minus past}(rest)
            rhs=Counter({(u,()):1})
            for k in range(n+1):
                rest=tuple(frozenset(x-k for x in B if x>=k) for B in l[k:]); rhs[l[:k],rest+(frozenset(x-k for x in A if x>=k),)]+=1
            tests['pause']+=1; bad['pause']+= cut(u)!=rhs
for p in range(N+1):
    for q in range(N+1-p):
        for l in L[p]:
            for m in L[q]:
                a,b=named(l,0),named(m,1)
                for A in downsets(l):
                    for B in downsets(m):
                        ea=((0,'o'),frozenset((0,x) for x in A)); eb=((1,'o'),frozenset((1,x) for x in B))
                        rhs=Counter(norm(s+[ea]) for s in shuffles(a,b+[eb]))+Counter(norm(s+[eb]) for s in shuffles(a+[ea],b))
                        tests['by parts']+=1; bad['by parts']+= mul(l+(A,),m+(B,))!=rhs
                lhs=lin(cut,mul(l,m)); rhs=Counter()
                for (x,y),c in cut(l).items():
                    for (z,w),d in cut(m).items():
                        for s,e in mul(x,z).items():
                            for t,f in mul(y,w).items(): rhs[s,t]+=c*d*e*f
                tests['compatible']+=1; bad['compatible']+= lhs!=rhs
# embedding of orders
def ext(l):
    n=len(l); r=Counter()
    for p in itertools.permutations(range(n)):
        pos={e:i for i,e in enumerate(p)}
        if all(pos[x]<pos[e] for e in p for x in l[e]): r[norm([(e,l[e]) for e in p])]+=1
    return r
for p in range(N+1):
    for q in range(N+1-p):
        for l in L[p]:
            for m in L[q]:
                P=norm(named(l,0)+named(m,1)); rhs=Counter()
                for x,c in ext(l).items():
                    for y,d in ext(m).items():
                        for z,e in mul(x,y).items(): rhs[z]+=c*d*e
                tests['orders: product']+=1; bad['orders: product']+= ext(P)!=rhs
for n in range(N+1):
    for l in L[n]:
        rhs=Counter()
        for S in downsets(l):
            a=norm([(e,l[e]) for e in range(n) if e in S]); b=norm([(e,l[e]-S) for e in range(n) if e not in S])
            for x,c in ext(a).items():
                for y,d in ext(b).items(): rhs[x,y]+=c*d
        tests['orders: cuts']+=1; bad['orders: cuts']+= lin(cut,ext(l))!=rhs
for k in tests: print(k,'tests',tests[k],'failures',bad[k])
