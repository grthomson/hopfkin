"""G2 checks 2: convolution = time concatenation; window matrix law; the 3+1 generator; unweighted Int."""
import sys
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from family import homs, chi, windows, int_family, kernel_dim
from collections import Counter

def wchi(P, W):  # weighted by window index multiset
    return chi(P, len(W), windows(W))

def concat(W1, W2):  # time concatenation: shift W2 after all of W1
    T = max([r for (l, r) in W1] + [0])
    return W1 + [(l + T + 1, r + T + 1) for (l, r) in W2]  # gap: no window of W2 R-precedes W1

def conv(P, W1, W2):  # (chi_W1 (x) chi_W2) Delta P, statuses of W2 renumbered after W1
    out = Counter()
    for (A, B), c in ps.delta(P).items():
        for k1, a in wchi(A, W1).items():
            for k2, b in wchi(B, W2).items():
                key = tuple(sorted(list(k1) + [(s + len(W1), m) for (s, m) in k2]))
                out[key] += c * a * b
    return out

ZETA, ALPHA, NEST = [(0, 0)], [(0, 1)], [(0, 3), (1, 2)]
INT3 = int_family(3)
fams = {"zeta": ZETA, "alpha": ALPHA, "nest": NEST, "Int3": INT3}
Ps = [P for n in range(5) for P in ps.all_posets(n)]
ok = all(conv(P, fams[a], fams[b]) == wchi(P, concat(fams[a], fams[b]))
         for P in Ps for a in fams for b in fams)
print("(a) chi_W1 * chi_W2 = chi_{W1 then W2}, all posets n<=4, 16 pairs of families:", ok)
CELL = concat(concat(ZETA, ALPHA), ZETA)
print("    cell family windows", CELL, "R =", sorted(windows(CELL)))

def M(P, W):  # (first start, last finish) matrix, weighted
    out = Counter()
    for f in homs(P, len(W), windows(W)):
        if f:
            out[(min(W[s][0] for s in f), max(W[s][1] for s in f), tuple(sorted(Counter(f).items())))] += 1
    return out

def mseq(MP, MQ):
    out = Counter()
    for (l, r, k1), a in MP.items():
        for (l2, r2, k2), b in MQ.items():
            if r <= l2:
                out[(l, r2, tuple(sorted((Counter(dict(k1)) + Counter(dict(k2))).items())))] += a * b
    return out

small = [P for n in range(1, 4) for P in ps.all_posets(n)]
ok = all(M(ps.seq(P, Q), W) == mseq(M(P, W), M(Q, W)) for W in [INT3, NEST + [(0, 0), (3, 3)], CELL]
         for P in small for Q in small)
print("(b) window matrix law M_{P;Q} = M_P . [r<=l'] . M_Q, nested + cell families, |P|,|Q|<=3:", ok)

a, b, c, d = 0, 1, 2, 3
base = [(a, b), (b, c)]
gen = Counter()
for S, sg in [((), 1), (((a, d),), -1), (((d, c),), -1), (((a, d), (d, c)), 1)]:
    gen[ps.mk("aaaa", base + list(S))] += sg
from family import good_relations
killed = all(sum(sg * chi(P, m, R)[key] for P, sg in gen.items()) == 0
             for m in range(1, 6) for R in good_relations(m)
             for key in set().union(*[chi(P, m, R).keys() for P in gen]))
W8 = int_family(8)
phi = Counter()
for P, sg in gen.items():
    for key, v in wchi(P, W8).items():
        if all(mult == 1 for (_, mult) in key):
            phi[key] += sg * v
print("(c) 3+1 generator: killed by all good (m<=5):", killed, "| squarefree Int_8 image nonzero terms:", sum(1 for v in phi.values() if v))
for n in ():
    intS = [(len(W), windows(W)) for k in range(1, 2 * n + 2) for W in [int_family(k)]]
    print(f"(d) n={n} unweighted Int_k, k<=2n+1: kernel dim", kernel_dim(n, intS, weighted=False))
