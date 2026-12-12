"""M4: kernel condition KerCond for log semantics, set-level (relational) vs linear.
Relational: fold F, split set S(P) = {(F(P|D), F(P|D^c)) : D downset}. KerCond: F(P)=F(Q) => S(P)=S(Q).
Linear: deconcatenation of the multiset of words of P equals sum_D L(P|D) (x) L(P|D^c)."""
import sys
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def L(P): return ps.linear_extensions(P)
def fset(P): return frozenset(L(P))
def fmul(P): return frozenset(L(P).items())
def comp(P, D): return frozenset(range(ps.size(P))) - D

def splits(F, P):
    return frozenset((F(ps.restrict(P, D)), F(ps.restrict(P, comp(P, D)))) for D in ps.downsets(P))

def kercond(F, Ps):
    g = defaultdict(set)
    for P in Ps: g[F(P)].add(splits(F, P))
    bad = [k for k, v in g.items() if len(v) > 1]
    return len(bad), len(g)

def linear_ok(P):
    lhs = defaultdict(int)
    for w, c in L(P).items():
        for k in range(len(w) + 1): lhs[(w[:k], w[k:])] += c
    rhs = defaultdict(int)
    for D in ps.downsets(P):
        for u, a in L(ps.restrict(P, D)).items():
            for v, b in L(ps.restrict(P, comp(P, D))).items(): rhs[(u, v)] += a * b
    return dict(lhs) == dict(rhs)

Ps = [P for n in range(0, 6) for P in ps.all_posets(n)]
a = lambda: ps.mk("a"); b = lambda: ps.mk("b")
ctl = [ps.par(a(), ps.seq(a(), b())), ps.seq(a(), ps.par(a(), b()))]
A2 = ps.seq(a(), a()); aa = ps.par(a(), a())
auto = [ps.par(A2, ps.par(A2, A2)), ps.par(A2, ps.seq(aa, aa))]
print("unlabelled<=5 posets:", len(Ps))
print("set logs KerCond (bad classes/classes):", kercond(fset, Ps))
print("multiset logs, relational KerCond:", kercond(fmul, Ps))
print("linear identity on all unlabelled<=5:", all(linear_ok(P) for P in Ps))
print("ctl a|(a;b) vs a;(a|b): set logs equal", fset(ctl[0]) == fset(ctl[1]),
      "| set KerCond", kercond(fset, ctl), "| multisets equal", fmul(ctl[0]) == fmul(ctl[1]),
      "| linear ok", all(linear_ok(P) for P in ctl))
print("C-auto: multiset logs", [dict(L(P)) for P in auto], "| linear ok", all(linear_ok(P) for P in auto))
print("C-auto pair relational KerCond (multiset):", kercond(fmul, auto))
print("N, 2+2, antichain3, chain3 linear ok:",
      all(linear_ok(P) for P in [ps.N(), ps.two_two(), ps.antichain(3), ps.chain(3)]))
