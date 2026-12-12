# S4 checks, part 2: set-level and bag-level resumability of status-matrix summaries,
# bag (N-valued) interleaving logs, edge (atom) provenance, interchange law.
import itertools
from collections import Counter
from prov import posets, restrict, downsets, M, cells, canon, show

def frz(c):
    return frozenset(c.items())

def splits(P, mode):
    n, _ = P
    S = set(); B = Counter()
    for D in downsets(P):
        a = frz(M(restrict(P, D), mode)); b = frz(M(restrict(P, set(range(n)) - D), mode))
        S.add((a, b)); B[(a, b)] += 1
    return S, B

def resumable_test(Ps, mode):
    groups = {}
    for P in Ps:
        groups.setdefault(frz(M(P, mode)), []).append(P)
    setfail = bagfail = 0; ex_set = ex_bag = None; npairs = 0
    for g in groups.values():
        for P, Q in itertools.combinations(g, 2):
            npairs += 1
            SP, BP = splits(P, mode); SQ, BQ = splits(Q, mode)
            if SP != SQ:
                setfail += 1; ex_set = ex_set or (P, Q)
            if BP != BQ:
                bagfail += 1; ex_bag = ex_bag or (P, Q)
    return npairs, setfail, bagfail, ex_set, ex_bag

# bag interleaving logs, one label: value = number of linear extensions times a^n
def linext(P):
    n, rel = P
    return sum(1 for perm in itertools.permutations(range(n))
               if all(perm.index(a) < perm.index(b) for (a, b) in rel))

# edge provenance: atoms R(x_a, x_b) for covering pairs a<.b carry token r_{st}
def covers(P):
    n, rel = P
    return [(a, b) for (a, b) in rel
            if not any((a, c) in rel and (c, b) in rel for c in range(n))]

def Medge(P):
    out = Counter()
    cv = covers(P)
    for f in cells(P):
        mono = tuple(sorted(Counter((f[a], f[b]) for (a, b) in cv).items()))
        out[(min(f), max(f), mono)] += 1
    return out

if __name__ == '__main__':
    allP = {n: posets(n) for n in range(6)}
    print("== resumability of status-matrix summaries (pairs of posets of equal size with equal value)")
    for mode in ['full', 'x', 'one']:
        for n in range(2, 6):
            npairs, sf, bf, es, eb = resumable_test(allP[n], mode)
            print(f"mode={mode} n={n}: colliding pairs {npairs}, set-split differs {sf}, bag-split differs {bf}")
            if es and n <= 4:
                print("   first set-level failure:", show(es[0]), "|", show(es[1]))
    print("== bag interleaving logs, one label: a;(a||a) vs (a||a);a")
    V = canon(3, frozenset({(0, 1), (0, 2)})); L = canon(3, frozenset({(1, 0), (2, 0)}))
    print("linext V =", linext(V), " linext Lambda =", linext(L))
    def bagsplits(P):
        n, _ = P
        return Counter((len(D), linext(restrict(P, D)), linext(restrict(P, set(range(n)) - D)))
                       for D in downsets(P))
    print("bag splits (|D|, e(D), e(D^c)) V:", sorted(bagsplits(V).items()))
    print("bag splits (|D|, e(D), e(D^c)) L:", sorted(bagsplits(L).items()))
    print("== edge provenance: (a||b);c, entry (lo,hi)=(d,p)")
    P = canon(3, frozenset({(0, 2), (1, 2)}))
    for k, v in sorted(Medge(P).items()):
        if k[0] == 0 and k[1] == 2:
            print("  ", k[2], v)
    print("== weak interchange (A*B).R(C*D) <= (A.R C)*(B.R D) on basis elements, all R on {d,a,p}")
    S = [(s, t) for s in range(3) for t in range(3) if s <= t]
    good = []
    for mask in range(1 << 9):
        R = {(i, j) for i in range(3) for j in range(3) if mask >> (3 * i + j) & 1}
        ok = True
        for (s1, t1), (s2, t2), (s3, t3), (s4, t4) in itertools.product(S, repeat=4):
            lhs = (max(t1, t2), min(s3, s4)) in R
            rhs = ((t1, s3) in R) and ((t2, s4) in R)
            if lhs and not rhs:
                ok = False; break
        # 'enlarging intervals' closure: (t,s) in R, t'<=t, s'>=s => (t',s') in R
        clos = all(((t2, s2) in R) for (t, s) in R for t2 in range(3) for s2 in range(3)
                   if t2 <= t and s2 >= s)
        if ok != clos:
            print("  mismatch", sorted(R))
        if ok:
            good.append(R)
    print("  relations with weak interchange:", len(good), "; all equal the up-closed ones (no mismatch printed)")
    print("  is ok3 among them:", ALLOWED_OK := ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} in good))
