"""G2-1 shadow review, item 4 (kernels) in the Boolean shadow.
Run: python shadow_kernel.py   (good: posets <= 5, k <= n statuses; windows: posets <= 4, k <= 4).
Reuses shadow_check.py (state enumeration, good relations, window relations, weighted tables).

(a) set-level cover: for every state f of P under R there is a semiorder (good R) / interval-order
    (window R) extension S of P on the same ground set with f a state of S.  Also the negative
    control: semiorder extensions do NOT cover for nested window families.
(b) linear straightening of every non-basis P in the basis (exact, over Q) and comparison with the
    Boolean data: Boolean class of P, support of P vs union of supports of the basis terms.
"""
import sys, itertools, importlib.util
from fractions import Fraction
from collections import defaultdict
spec = importlib.util.spec_from_file_location("sc", __file__.replace("shadow_kernel.py", "shadow_check.py"))
sc = importlib.util.module_from_spec(spec); spec.loader.exec_module(sc)
ps = sc.ps

def labelled_posets(n):
    seen = set()
    for P in ps.all_posets(n):
        for p in itertools.permutations(range(n)):
            seen.add(frozenset((p[a], p[b]) for (a, b) in P[1]))
    return list(seen)

def iso(rel, n):
    return ps.canon(("a",) * n, tuple(sorted(rel)))

def cover(n, rels_by_k, cls, label):
    L = labelled_posets(n)
    good_ext = [S for S in L if cls(iso(S, n))]
    good_ext.sort(key=len)
    fails = tested = 0
    for P in ps.all_posets(n):
        Prel = frozenset(P[1])
        exts = [S for S in good_ext if Prel <= S]
        for k in range(1, n + 1):
            for R in rels_by_k[k]:
                for f in sc.states(P, R, k):
                    tested += 1
                    allowed = {(x, y) for x in range(n) for y in range(n) if x != y and (f[x], f[y]) in R}
                    if not any(S <= allowed for S in exts):
                        fails += 1
    print(f" cover[{label}] n={n}: states tested {tested}, not covered by a {cls.__name__} extension: {fails}")
    return fails

def straighten(n, rels_by_k, cls, label):
    Ps = ps.all_posets(n)
    fam = sc.functionals(n, rels_by_k)
    T = {P: sc.table(P, fam, True) for P in Ps}
    basis = [P for P in Ps if cls(P)]
    keys = sorted({k for P in Ps for k in T[P]})
    rows = [[Fraction(T[B].get(k, 0)) for k in keys] for B in basis]
    track = [[Fraction(int(i == j)) for j in range(len(basis))] for i in range(len(basis))]
    piv = []; r = 0
    for c in range(len(keys)):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; track[r], track[p] = track[p], track[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]; track[r] = [x * inv for x in track[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                fc = rows[i][c]
                rows[i] = [x - fc * y for x, y in zip(rows[i], rows[r])]
                track[i] = [x - fc * y for x, y in zip(track[i], track[r])]
        piv.append(c); r += 1
    assert r == len(basis), "basis series not independent"
    supp = {P: frozenset(k for k, m in T[P].items() if m) for P in Ps}
    stats = defaultdict(int)
    for P in Ps:
        if cls(P): continue
        v = [Fraction(T[P].get(k, 0)) for k in keys]
        coeff = [Fraction(0)] * len(basis)
        for i, c in enumerate(piv):
            a = v[c]
            if a:
                v = [x - a * y for x, y in zip(v, rows[i])]
                coeff = [x + a * y for x, y in zip(coeff, track[i])]
        assert all(x == 0 for x in v), "P not in span of basis"
        terms = {basis[j]: coeff[j] for j in range(len(basis)) if coeff[j]}
        exts = {iso(S, n) for S in labelled_posets(n) if frozenset(P[1]) <= S and cls(iso(S, n))}
        u_all = frozenset().union(*[supp[B] for B in terms])
        u_pos = frozenset().union(*[supp[B] for B, c in terms.items() if c > 0])
        same = [Q for Q in Ps if Q != P and supp[Q] == supp[P]]
        stats["nonbasis"] += 1
        stats["terms are extensions of P"] += set(terms) <= exts
        stats["supp = union of positive-term supports"] += (u_pos == supp[P])
        stats["supp = union of all-term supports"] += (u_all == supp[P])
        stats["Boolean-equal to some other poset"] += bool(same)
        stats["Boolean-equal to a single basis poset"] += any(cls(Q) for Q in same)
        stats["linear straightening is a single basis term"] += (len(terms) == 1)
        if n == 4 or (same and n == 5 and stats["printed"] < 12):
            stats["printed"] += 1
            print(f"   {P[1]} = " + " + ".join(f"({c})*{B[1]}" for B, c in terms.items())
                  + f"  | Boolean-equal to {[Q[1] for Q in same]}")
    pairs_basis = sum(1 for i, P in enumerate(basis) for Q in basis[i + 1:] if supp[P] == supp[Q])
    print(f" straighten[{label}] n={n}: " + ", ".join(f"{k} {v}" for k, v in stats.items() if k != "printed")
          + f", basis pairs Boolean-equal {pairs_basis}")

if __name__ == "__main__":
    good = {k: sc.good_rels(k) for k in range(1, 6)}
    wins = {k: sc.win_rels(k) for k in range(1, 5)}
    nested = {k: [R for R in wins[k] if not any(sc.good_on(set(R), o) for o in itertools.permutations(range(k)))]
              for k in range(1, 5)}
    print("== (a) set-level cover")
    for n in (3, 4, 5): cover(n, good, sc.is_semi, "good")
    for n in (3, 4): cover(n, wins, ps.is_interval, "windows")
    for n in (3, 4): cover(n, nested, sc.is_semi, "non-good windows vs semiorder ext (control)")
    print("== (b) linear straightening vs Boolean shadow")
    straighten(4, good, sc.is_semi, "good")
    straighten(4, wins, ps.is_interval, "windows")
    straighten(5, good, sc.is_semi, "good")
