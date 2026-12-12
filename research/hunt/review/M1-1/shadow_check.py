"""M1-1 shadow: Boolean (set-level) version of the ext pairing and the kernels K_C.
Boolean ext E(P,Q) = [ext(P,Q) > 0]; kernel K_C -> equivalence P ~_C P' iff Up_C(P) = Up_C(P'),
Up_C(P) = {Q in C : E(P,Q)}.  Posets: unlabelled, n <= 5.  Run: python shadow_check.py
"""
import sys, itertools, random
from functools import lru_cache
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

NMAX = 5
PO = {n: ps.all_posets(n) for n in range(NMAX + 1)}
ALL = [P for n in range(NMAX + 1) for P in PO[n]]


@lru_cache(maxsize=None)
def E(P, Q):
    n = ps.size(P)
    if ps.size(Q) != n:
        return False
    q = set(Q[1])
    if len(P[1]) > len(q):
        return False
    return any(all((phi[a], phi[b]) in q for (a, b) in P[1]) for phi in itertools.permutations(range(n)))


def has_ind(P, k, pat):
    return ps.size(P) >= k and ps._has_induced(P, k, pat)


THREE_ONE = [(0, 1), (0, 2), (1, 2)]
NAMED = {
    "chains": ps.is_chain,
    "antichains": ps.is_antichain,
    "weak": ps.is_weak,
    "semi": lambda P: not has_ind(P, 4, ps.TWO_TWO) and not has_ind(P, 4, THREE_ONE),
    "interval": ps.is_interval,
    "SP": ps.is_sp,
    "width<=2": lambda P: not has_ind(P, 3, []),
    "forests": ps.is_forest_rootmax,
    "all": lambda P: True,
}


def subsets_restr(P):
    n = ps.size(P)
    return {ps.restrict(P, s) for r in range(n + 1) for s in itertools.combinations(range(n), r)}


def hereditary(C):
    return all(R in C for Q in C for R in subsets_restr(Q))


def seq_closed(C, nmax):
    return all(ps.seq(a, b) in C for a in C for b in C if ps.size(a) + ps.size(b) <= nmax)


def analyse(C, nmax):
    """Boolean shadow tests for class C (a set of keys, sizes <= nmax)"""
    Cn = {n: [Q for Q in PO[n] if Q in C] for n in range(nmax + 1)}
    up = {P: frozenset(Q for Q in Cn[ps.size(P)] if E(P, Q)) for n in range(nmax + 1) for P in PO[n]}
    res = {}
    # classes vs |C_n|; does every class contain a member of C?
    res["classes"] = [len(set(up[P] for P in PO[n])) for n in range(nmax + 1)]
    res["|C_n|"] = [len(Cn[n]) for n in range(nmax + 1)]
    cls_meets_C = all(any(up[Q] == up[P] for Q in Cn[ps.size(P)]) for P in ALL if ps.size(P) <= nmax)
    res["each class meets C"] = cls_meets_C
    groups = {}
    for P in up:
        groups.setdefault((ps.size(P), up[P]), []).append(P)
    pairs = [(P, P2) for g in groups.values() for P, P2 in itertools.combinations(g, 2)]
    # par-congruence
    ok = True
    for P, P2 in pairs:
        for b in range(nmax - ps.size(P) + 1):
            for R in PO[b]:
                if up[ps.par(P, R)] != up[ps.par(P2, R)]:
                    ok = False; break
            if not ok: break
        if not ok: break
    res["par-congruence"] = ok

    # Delta compatibility, semimodule version (tested against C x C)
    def dC(P):
        out = set()
        n = ps.size(P)
        for D in ps.downsets(P):
            a, b = ps.restrict(P, D), ps.restrict(P, set(range(n)) - D)
            out |= {(Q1, Q2) for Q1 in up[a] for Q2 in up[b]}
        return out
    res["Delta-compat (vs CxC)"] = all(dC(P) == dC(P2) for P, P2 in pairs)

    # Delta compatibility, strong version (set of class pairs)
    def dcls(P):
        n = ps.size(P)
        return {(up[ps.restrict(P, D)], up[ps.restrict(P, set(range(n)) - D)]) for D in ps.downsets(P)}
    res["Delta-compat (class pairs)"] = all(dcls(P) == dcls(P2) for P, P2 in pairs)
    res["hereditary"] = hereditary(C)
    res["seq-closed"] = seq_closed(C, nmax)
    return res, up


def main():
    # pairing identities over B (and over N, as a sanity check)
    bad = 0
    for n in range(NMAX + 1):
        for P in PO[n]:
            for k in range(n + 1):
                for Q1 in PO[k]:
                    for Q2 in PO[n - k]:
                        lhs = any(E(ps.restrict(P, D), Q1) and E(ps.restrict(P, set(range(n)) - D), Q2)
                                  for D in ps.downsets(P))
                        bad += lhs != E(P, ps.seq(Q1, Q2))
    print("Boolean identity OR_D E(P|D,Q1)E(P|Dc,Q2) = E(P,Q1;Q2), n<=5: failures", bad)
    bad = 0
    for a in range(NMAX + 1):
        for b in range(NMAX - a + 1):
            for P in PO[a]:
                for P2 in PO[b]:
                    for Q in PO[a + b]:
                        lhs = any(E(P, ps.restrict(Q, S)) and E(P2, ps.restrict(Q, set(range(a + b)) - set(S)))
                                  for S in itertools.combinations(range(a + b), a))
                        bad += lhs != E(ps.par(P, P2), Q)
    print("Boolean identity E(P||P',Q) = OR_S ..., n<=5: failures", bad)
    # Boolean pairing injective on basis elements (P -> E(P,.) as a set)?
    inj = all(len({frozenset(Q for Q in PO[n] if E(P, Q)) for P in PO[n]}) == len(PO[n]) for n in range(NMAX + 1))
    print("P -> {Q : E(P,Q)} injective on iso classes, n<=5:", inj)

    print("\nNamed classes, n<=5")
    for name, pred in NAMED.items():
        C = {P for P in ALL if pred(P)}
        r, _ = analyse(C, NMAX)
        print(name, r)

    # random / exhaustive truncated classes: compare criteria
    print("\nExhaustive: all iso-closed C containing EMPTY, posets of size <= 3 (2^8 classes)")
    tally = {}
    small = [P for n in range(4) for P in PO[n] if P != ps.EMPTY]
    for mask in range(1 << len(small)):
        C = {ps.EMPTY} | {small[i] for i in range(len(small)) if mask >> i & 1}
        r, _ = analyse(C, 3)
        key = (r["hereditary"], r["par-congruence"], r["seq-closed"], r["Delta-compat (vs CxC)"], r["Delta-compat (class pairs)"])
        tally[key] = tally.get(key, 0) + 1
    print("(hered, par-cong, seq-closed, Dcompat CxC, Dcompat classpairs): count")
    for k, v in sorted(tally.items()):
        print(" ", k, v)

    print("\nRandom C on sizes <= 4 (2000 samples, half forced to contain pt, chain2)")
    rnd = random.Random(1)
    small4 = [P for n in range(5) for P in PO[n] if P != ps.EMPTY]
    tally = {}
    for t in range(2000):
        p = rnd.choice([0.3, 0.6, 0.85, 0.95])
        C = {ps.EMPTY} | {P for P in small4 if rnd.random() < p}
        if t % 2:
            C |= {ps.chain(1), ps.chain(2), ps.antichain(2)}
        r, _ = analyse(C, 4)
        key = (r["hereditary"], r["par-congruence"], r["seq-closed"], r["Delta-compat (vs CxC)"], r["Delta-compat (class pairs)"])
        tally[key] = tally.get(key, 0) + 1
    for k, v in sorted(tally.items()):
        print(" ", k, v)


if __name__ == "__main__":
    main()
