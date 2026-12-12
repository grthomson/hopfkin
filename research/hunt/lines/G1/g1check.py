"""G1 checks: block gluing lemma (GL), Sigma as class-closure of Sigma2, cell-level growth law.
Run: python research/hunt/lines/G1/g1check.py"""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

D, A, P = 0, 1, 2  # done < active < pending


def ok3(s, t):
    return s == D or t == P


def ok2(s, t):  # on {D, P}
    return ok3(s, t)


def cls(vals):
    vals = list(vals)
    if all(v == D for v in vals):
        return D
    if all(v == P for v in vals):
        return P
    return A


def homs(Q, alphabet, ok):
    n = ps.size(Q)
    for f in itertools.product(alphabet, repeat=n):
        if all(ok(f[a], f[b]) for (a, b) in Q[1]):
            yield f


def poly(Q, alphabet=(D, A, P)):
    c = {}
    for f in homs(Q, alphabet, ok3):
        k = sum(1 for v in f if v == A)
        c[k] = c.get(k, 0) + 1
    return c


def padd(*ps_):
    out = {}
    for p in ps_:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def pmul(p, q):
    out = {}
    for a, u in p.items():
        for b, v in q.items():
            out[a + b] = out.get(a + b, 0) + u * v
    return out


def nonempty_subsets(n):
    for r in range(1, n + 1):
        yield from itertools.combinations(range(n), r)


def check_GL(nmax, alphabet, tag):
    tested = bad = 0
    for n in range(1, nmax + 1):
        for Q in ps.all_posets(n):
            lt = set(Q[1])
            subs = list(nonempty_subsets(n))
            pairs = [(X, Y) for X in subs for Y in subs if all((x, y) in lt for x in X for y in Y)]
            for f in itertools.product(alphabet, repeat=n):  # all labellings, not only homs
                for X, Y in pairs:
                    lhs = all(ok3(f[x], f[y]) for x in X for y in Y)
                    rhs = ok3(cls(f[x] for x in X), cls(f[y] for y in Y))
                    tested += 1
                    bad += lhs != rhs
    print(f"GL[{tag}] n<={nmax}: {tested} (labelling, complete pair) tested, {bad} failures")


def grow(Q, S):
    n = ps.size(Q)
    rel = list(Q[1]) + [(s, n) for s in S]
    return ps.mk(Q[0] + ("a",), rel)


def check_growth(nmax):
    tested = bad = 0
    for n in range(0, nmax + 1):
        for Q in (ps.all_posets(n) if n else [ps.EMPTY]):
            for r in range(n + 1):
                for S in itertools.combinations(range(n), r):
                    downS = {a for (a, b) in Q[1] if b in S} | set(S)
                    rest = ps.restrict(Q, [v for v in range(n) if v not in downS]) if len(downS) < n else ps.EMPTY
                    lhs = poly(grow(Q, S))
                    rhs = padd(poly(Q), pmul({0: 1, 1: 1}, poly(rest)))
                    cl = len(list(homs(grow(Q, S), (D, P), ok3)))
                    cr = len(list(homs(Q, (D, P), ok3))) + len(list(homs(rest, (D, P), ok3)))
                    tested += 1
                    bad += (lhs != rhs) + (cl != cr)
    print(f"cell growth n<={nmax} (+1): {tested} (P,S) tested, {bad} failures")


def check_seq(nmax):
    tested = bad = 0
    for n in range(1, nmax + 1):
        for m in range(1, nmax + 1 - n):
            for Q1 in ps.all_posets(n):
                for Q2 in ps.all_posets(m):
                    lhs = poly(ps.seq(Q1, Q2))
                    rhs = padd(poly(Q2), poly(Q1), {0: -1})
                    tested += 1
                    bad += lhs != rhs
    print(f"seq via GL n+m<={nmax}: {tested} pairs, {bad} failures")


if __name__ == "__main__":
    check_GL(5, (D, A, P), "Sigma")
    check_GL(5, (D, P), "Sigma2 labels, classes in Sigma")
    check_growth(4)
    check_seq(5)
    for name, Q in [("C-auto L", ps.par(ps.par(ps.chain(2), ps.chain(2)), ps.chain(2))),
                    ("C-auto R", ps.par(ps.chain(2), ps.seq(ps.antichain(2), ps.antichain(2)))),
                    ("C-N", ps.N()), ("chain3", ps.chain(3)), ("anti3", ps.antichain(3))]:
        print(name, dict(sorted(poly(Q).items())))
