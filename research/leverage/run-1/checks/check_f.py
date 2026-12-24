"""run-1 checks (posets with <= 5 elements only, as the brief allows).

(1) Collisions of the pause polynomial f_P(a,z,b) = sum_D b^|D| (a+z)^|N_D| a^(n-|D|-|N_D|),
    which carries the same information as the multiset {(|D|, |N_D|) : D in J(P)}.
    Report collisions overall, among rooted trees (roots maximal) and among forests.
(2) Real-rootedness (Sturm, exact) and log-concavity of c(z) = f_P(1,z,1) = sum_D (1+z)^|N_D|.
"""
import sys
from fractions import Fraction
from collections import defaultdict, Counter
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps


def mins_outside(P, D):
    n = ps.size(P)
    rel = set(P[1])
    rest = [v for v in range(n) if v not in D]
    return [v for v in rest if not any((u, v) in rel for u in rest)]


def fkey(P):
    return tuple(sorted(Counter((len(D), len(mins_outside(P, D))) for D in ps.downsets(P)).items()))


def desc(P):
    return "n=%d rels=%s" % (ps.size(P), [(a, b) for (a, b) in P[1]])


def is_tree(P):
    return ps.is_forest_rootmax(P) and ps.is_connected(P)


# ---------- polynomials as coefficient lists (index = degree), exact
def pmul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def prem(a, b):
    a = trim(a); b = trim(b)
    a = [Fraction(x) for x in a]
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        sh = len(a) - len(b)
        for i, y in enumerate(b):
            a[i + sh] -= c * y
        a = trim(a)
        if len(a) == 1 and a[0] == 0:
            break
    return a


def deriv(p):
    return [i * p[i] for i in range(1, len(p))] or [Fraction(0)]


def sign_changes(seq):
    s = [x for x in seq if x != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


def real_roots(p):
    """number of distinct real roots via Sturm; also returns degree"""
    p = trim([Fraction(x) for x in p])
    deg = len(p) - 1
    if deg <= 0:
        return 0, deg
    seq = [p, deriv(p)]
    while True:
        r = prem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-x for x in r])
        if len(seq[-1]) == 1:
            break
    at_minus = [q[-1] * (-1) ** (len(q) - 1) for q in seq]
    at_plus = [q[-1] for q in seq]
    g = seq[-1]  # gcd up to scalar
    return sign_changes(at_minus) - sign_changes(at_plus), deg, len(trim(g)) - 1


def cpoly(P):
    out = [Fraction(0)]
    for D in ps.downsets(P):
        k = len(mins_outside(P, D))
        term = [Fraction(1)]
        for _ in range(k):
            term = pmul(term, [Fraction(1), Fraction(1)])
        out = [(out[i] if i < len(out) else 0) + (term[i] if i < len(term) else 0)
               for i in range(max(len(out), len(term)))]
    return trim(out)


def has_claw(P):
    """element comparable to three pairwise incomparable elements"""
    n = ps.size(P)
    rel = set(P[1])
    comp = lambda x, y: (x, y) in rel or (y, x) in rel
    import itertools
    for x in range(n):
        nb = [y for y in range(n) if y != x and comp(x, y)]
        for t in itertools.combinations(nb, 3):
            if not any(comp(t[i], t[j]) for i in range(3) for j in range(i + 1, 3)):
                return True
    return False


if __name__ == "__main__":
    for n in range(1, 6):
        Ps = ps.all_posets(n)
        groups = defaultdict(list)
        for P in Ps:
            groups[fkey(P)].append(P)
        coll = [g for g in groups.values() if len(g) > 1]
        trees = [P for P in Ps if is_tree(P)]
        forests = [P for P in Ps if ps.is_forest_rootmax(P)]
        tcoll = [g for g in coll if sum(map(is_tree, g)) > 1]
        fcoll = [g for g in coll if sum(map(ps.is_forest_rootmax, g)) > 1]
        print("n=%d posets=%d distinct f=%d collision classes=%d | trees=%d tree-collisions=%d | "
              "forests=%d forest-collisions=%d" % (n, len(Ps), len(groups), len(coll), len(trees),
                                                    len(tcoll), len(forests), len(fcoll)))
        for g in coll:
            print("   collide:", [desc(P) + (" TREE" if is_tree(P) else "") +
                                  (" SP" if ps.is_sp(P) else " notSP") for P in g])
    Nn = ps.N()
    print("f_N key:", fkey(Nn), " collides with", [desc(P) for P in ps.all_posets(4)
                                                  if fkey(P) == fkey(Nn) and P != Nn])
    print()
    print("--- real-rootedness / log-concavity of c(z)=f_P(1,z,1)")
    for n in range(1, 6):
        bad_rr, bad_lc, claw_rr = [], [], 0
        Ps = ps.all_posets(n)
        nclaw = 0
        for P in Ps:
            c = cpoly(P)
            nr, deg, gdeg = real_roots(c)
            claw = has_claw(P)
            nclaw += claw
            # count real roots with multiplicity: distinct roots + multiplicity excess (gcd degree)
            if nr + gdeg < deg:
                bad_rr.append((desc(P), [int(x) for x in c], claw))
            if any(c[k] * c[k] < c[k - 1] * c[k + 1] for k in range(1, len(c) - 1)):
                bad_lc.append((desc(P), [int(x) for x in c]))
        print("n=%d posets=%d with-claw=%d not-real-rooted=%d (all with claw: %s) not-log-concave=%d"
              % (n, len(Ps), nclaw, len(bad_rr), all(b[2] for b in bad_rr), len(bad_lc)))
        for b in bad_rr:
            print("   not RR:", b)
        for b in bad_lc:
            print("   not LC:", b)
