# S4 checks, part 3: which status-matrix collisions are between series-parallel (N-free) posets;
# the controls (chain, antichain, N, C-auto, rooted).
import itertools
from collections import Counter
from prov import posets, M, canon, show, cells
from prov2 import frz, splits

def nfree(P):
    n, rel = P
    lt = lambda a, b: (a, b) in rel
    for a, b, c, d in itertools.permutations(range(n), 4):
        # induced N: a<c, b<c, b<d, a not< d, and a,b incomparable, c,d incomparable
        if lt(a, c) and lt(b, c) and lt(b, d) and not lt(a, d) and not lt(d, a) \
           and not lt(a, b) and not lt(b, a) and not lt(c, d) and not lt(d, c):
            return False
    return True

for mode in ['full', 'x', 'one']:
    for n in [4, 5]:
        g = {}
        for P in posets(n):
            g.setdefault(frz(M(P, mode)), []).append(P)
        cls = [v for v in g.values() if len(v) > 1]
        spsp = [(P, Q) for v in cls for P, Q in itertools.combinations(v, 2) if nfree(P) and nfree(Q)]
        print(f"mode={mode} n={n}: collision classes {len(cls)}, SP-SP colliding pairs {len(spsp)}")
        if mode == 'full':
            for v in cls:
                print("   class:", [show(P) + (" SP" if nfree(P) else " nonSP") for P in v])

def chain(n): return canon(n, frozenset((i, j) for i in range(n) for j in range(i + 1, n)))
def anti(n): return canon(n, frozenset())
print("C-lin chain3 M(one):", sorted(M(chain(3), 'one').items()))
print("C-anti anti3 M(one):", sorted(M(anti(3), 'one').items()))
Npos = canon(4, frozenset({(0, 2), (1, 2), (1, 3)}))
C3pt = canon(4, frozenset({(0, 1), (0, 2), (1, 2)}))
print("C-N: M_full(N) == M_full(C3||pt):", M(Npos, 'full') == M(C3pt, 'full'),
      "; #cells", sum(M(Npos, 'one').values()), sum(M(C3pt, 'one').values()))
SN, _ = splits(Npos, 'full'); SC, _ = splits(C3pt, 'full')
print("   split sets equal:", SN == SC, "; |splits N|, |splits C3||pt|:", len(SN), len(SC))
# C-auto: (a;a)||(a;a)||(a;a) vs (a;a)||((a||a);(a||a)), one label
A1 = (6, frozenset({(0, 1), (2, 3), (4, 5)}))
A2 = (6, frozenset({(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)}))
def Mraw(P):
    c = Counter()
    for f in cells(P):
        c[(min(f), max(f), f.count(0), f.count(1), f.count(2))] += 1
    return c
print("C-auto: #cells", sum(Mraw(A1).values()), sum(Mraw(A2).values()), "; equal M:", Mraw(A1) == Mraw(A2))
