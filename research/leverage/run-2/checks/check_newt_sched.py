"""Seeds 9 and 6.

(9) Newton polygon of f_P in the coordinates (|D|, |I minus D|). Since every subset of N_D may be active,
    Newt(f_P) = conv{(d,0), (d,w_d)} with w_d = max over cuts of size d of |N_D|; its shape is the upper
    concave hull of (d, w_d). Kill test of the brief: is Newt determined by (n, width, height)?
    All orders n <= 7. Also: number of f-distinct SP orders that share a Newton polygon.
(6) Exact run laws of three schedulers on the controls, as rationals:
      RW: pick a uniformly random enabled task;  RP: uniformly random priority order, always run the
      highest-priority enabled task (PCT with no change points);  U: uniform over runs.
    Reported: whether each law is compatible with ; (concatenation) and with || (uniform shuffle of the
    component laws), total-variation distance from U, and the least probability of a depth-2 ordering
    constraint (x before y, over incomparable pairs, both orders).
"""
import itertools
import sys
import time
from collections import defaultdict
from fractions import Fraction
from math import factorial

sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
import check_psi as c  # noqa: E402


def upper_hull(pts):
    pts = sorted(pts)
    hull = []
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    return tuple(hull)


def newt(down):
    n = len(down)
    E = (1 << n) - 1
    w = defaultdict(int)
    for D in c.downsets(down):
        k = sum(1 for v in c.bits(E & ~D) if not (down[v] & ~D))
        w[c.pc(D)] = max(w[c.pc(D)], k)
    return upper_hull([(d, w[d]) for d in range(n + 1)])


def width(down):
    n = len(down)
    best = 0
    for m in range(1 << n):
        if all(not (down[v] & m) for v in c.bits(m)):
            best = max(best, c.pc(m))
    return best


def height(down):
    n = len(down)
    h = [0] * n
    for v in sorted(range(n), key=lambda v: c.pc(down[v])):
        h[v] = 1 + max((h[u] for u in c.bits(down[v])), default=0)
    return max(h) if n else 0


# ------------------------------------------------------------------ schedulers


def runs(down):
    n = len(down)
    out = []

    def rec(D, word):
        en = [v for v in range(n) if not (D >> v) & 1 and not (down[v] & ~D)]
        if not en:
            out.append(tuple(word))
            return
        for v in en:
            rec(D | (1 << v), word + [v])
    rec(0, [])
    return out


def law_RW(down):
    n = len(down)
    law = {}
    for r in runs(down):
        p, D = Fraction(1), 0
        for v in r:
            en = sum(1 for u in range(n) if not (D >> u) & 1 and not (down[u] & ~D))
            p /= en
            D |= 1 << v
        law[r] = p
    return law


def law_RP(down):
    n = len(down)
    law = defaultdict(Fraction)
    for perm in itertools.permutations(range(n)):
        prio = {v: i for i, v in enumerate(perm)}
        D, word = 0, []
        while len(word) < n:
            en = [u for u in range(n) if not (D >> u) & 1 and not (down[u] & ~D)]
            v = min(en, key=lambda t: prio[t])
            word.append(v)
            D |= 1 << v
        law[tuple(word)] += Fraction(1, factorial(n))
    return dict(law)


def law_U(down):
    rs = runs(down)
    return {r: Fraction(1, len(rs)) for r in rs}


def tv(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, 0) - q.get(k, 0)) for k in keys) / 2


def min_depth2(down, law):
    n = len(down)
    best = None
    for x in range(n):
        for y in range(n):
            if x != y and not ((down[y] >> x) & 1 or (down[x] >> y) & 1):
                pr = sum(p for r, p in law.items() if r.index(x) < r.index(y))
                best = pr if best is None else min(best, pr)
    return best


def shuffle_compatible(down, law, comps):
    """is the law the uniform shuffle of its marginals on the given components (lists of vertices)?"""
    if len(comps) < 2:
        return True
    # marginal on each component, and the interleaving pattern
    marg = [defaultdict(Fraction) for _ in comps]
    which = {v: i for i, cp in enumerate(comps) for v in cp}
    for r, p in law.items():
        for i, cp in enumerate(comps):
            marg[i][tuple(v for v in r if v in cp)] += p
    sizes = [len(cp) for cp in comps]
    nsh = factorial(sum(sizes))
    for s in sizes:
        nsh //= factorial(s)
    for r, p in law.items():
        q = Fraction(1, nsh)
        for i, cp in enumerate(comps):
            q *= marg[i][tuple(v for v in r if v in cp)]
        if q != p:
            return False
    return True


def main():
    t0 = time.time()
    levels = c.all_orders(7)
    print("(9) Newton polygons, all orders n <= 7")
    for n in range(1, 8):
        groups = defaultdict(set)
        spnewt = defaultdict(set)
        for P in levels[n]:
            nw = newt(P)
            groups[(width(P), height(P))].add(nw)
            if not c.has_N(P):
                spnewt[nw].add(c.fpoly(P, (1 << n) - 1))
        varying = sum(1 for g in groups.values() if len(g) > 1)
        shared = sum(1 for g in spnewt.values() if len(g) > 1)
        print("   n=%d (width,height) classes=%d, classes with more than one polygon=%d; "
              "polygons shared by f-distinct SP orders=%d" % (n, len(groups), varying, shared))
    ex = [("C3||C1", (0, 1, 3, 0)), ("2+2", (0, 1, 0, 4)), ("N", (0, 0, 3, 2)), ("A2;C2", (0, 0, 3, 7))]
    for name, P in ex:
        print("   %-6s width=%d height=%d upper hull=%s" % (name, width(P), height(P), newt(P)))
    print("(%.1fs)" % (time.time() - t0))

    print("\n(6) scheduler laws on controls")
    ctr = {
        "C-lin C3": ((0, 1, 3), [[0, 1, 2]]),
        "C-anti A3": ((0, 0, 0), [[0], [1], [2]]),
        "C-N": ((0, 0, 3, 2), [[0, 1, 2, 3]]),
        "C-V": ((0, 0, 3), [[0, 1, 2]]),
        "C3||C1": ((0, 1, 3, 0), [[0, 1, 2], [3]]),
        "C2||C2": ((0, 1, 0, 4), [[0, 1], [2, 3]]),
        "C4||C1": ((0, 1, 3, 7, 0), [[0, 1, 2, 3], [4]]),
    }
    for name, (P, comps) in ctr.items():
        U = law_U(P)
        for lname, law in (("RW", law_RW(P)), ("RP", law_RP(P)), ("U", U)):
            print("   %-9s %s: TV from U=%s  ||-compatible=%s  min Pr[depth-2 constraint]=%s" % (
                name, lname, tv(law, U), shuffle_compatible(P, law, comps), min_depth2(P, law)))
    print("   C4||C1, position of the lone task under RW / RP / U:")
    P = (0, 1, 3, 7, 0)
    for lname, law in (("RW", law_RW(P)), ("RP", law_RP(P)), ("U", law_U(P))):
        pos = defaultdict(Fraction)
        for r, p in law.items():
            pos[r.index(4) + 1] += p
        print("      %s: %s" % (lname, [str(pos[j]) for j in range(1, 6)]))
    print("(%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
