"""Set-level congruence spot check on the k=0 collision supp(2+2)=supp(N), contexts of size 1 (n=5)."""
import sys
sys.path.insert(0, ".")
import itertools
from shadow_check import marked, ext_m, k_of
import posets as ps
A=('z',)*4
two2=ps.canon(A,((0,1),(2,3))); Np=ps.canon(A,((0,1),(2,3),(0,3)))
def S(P):
    n=ps.size(P); k=k_of(P)
    Ts=[T for T in marked(n) if k_of(T)==k and ps.is_interval((('a',)*n,T[1]))]
    return frozenset(T for T in Ts if ext_m(P,T))
def ctx(P, f):
    lab=list(P[0]); rel=list(P[1]); n=len(lab)
    if f=='par_pending': lab.append('z')
    if f=='par_active': lab.append('0')
    if f=='seq_below': lab=['z']+lab; rel=[(a+1,b+1) for a,b in rel]+[(0,i+1) for i in range(n)]
    if f=='seq_above': lab.append('z'); rel+= [(i,n) for i in range(n)]
    return ps.canon(tuple(lab),tuple(sorted(ps.tclose(len(lab),rel))))
for f in ['par_pending','par_active','seq_below','seq_above']:
    print(f, S(ctx(two2,f))==S(ctx(Np,f)))
