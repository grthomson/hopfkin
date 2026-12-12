# S4 checks, part 5: relation of the fully graded status polynomial to Gamma(P) in QSym (ABS image).
# Gamma(P) = sum over strict chains of down-sets 0=D0<...<Dk=P of M_alpha, alpha = block sizes.
import itertools
from collections import Counter
from prov import posets, M, downsets, show
from prov3 import nfree
from prov2 import frz

def gamma(P):
    n, rel = P
    J = downsets(P)
    out = Counter()
    def go(D, comp):
        if len(D) == n:
            out[tuple(comp)] += 1; return
        for E in J:
            if D < E:
                go(E, comp + [len(E) - len(D)])
    go(frozenset(), [])
    return frz(out)

for n in range(1, 6):
    Ps = posets(n)
    G = {}; Mm = {}
    for P in Ps:
        G.setdefault(gamma(P), []).append(P)
    # M factors through Gamma?
    fact = all(len({frz(M(P, 'full')) for P in v}) == 1 for v in G.values())
    gcls = [v for v in G.values() if len(v) > 1]
    spsp = sum(1 for v in G.values() for P, Q in itertools.combinations(v, 2) if nfree(P) and nfree(Q))
    nM = len({frz(M(P, 'full')) for P in Ps}); nG = len(G)
    print(f"n={n}: posets {len(Ps)}, distinct Gamma {nG}, distinct M_full {nM}, M factors through Gamma: {fact}, Gamma SP-SP collisions {spsp}")
    for v in gcls:
        print("   Gamma class:", [show(P) + (' SP' if nfree(P) else ' nonSP') for P in v])
