"""G4 checks: the 2+2 square of cells, run version, straightening union, colimit fibres.
Run: python g4check.py   (posets <= 5, one label)"""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

D, A, Pn = 0, 1, 2  # done, active, pending


def cells(n, rel):
    out = set()
    for c in itertools.product((D, A, Pn), repeat=n):
        if all(c[x] == D or c[y] == Pn for (x, y) in rel):
            out.add(c)
    return out


def closed(n, rel):
    return frozenset(ps.tclose(n, rel))


def acyclic(n, rel):
    return all(x != y for (x, y) in rel)


def induced22(n, rel):
    s = set(rel)
    for a, b, c, d in itertools.permutations(range(n), 4):
        if (a, b) in s and (c, d) in s and all(
                (x, y) not in s and (y, x) not in s for (x, y) in [(a, d), (c, b), (a, c), (b, d)]):
            yield a, b, c, d


def runs(n, rel):
    """complete runs of the cell machine as lists of cells"""
    start = tuple([Pn] * n)
    out = []

    def go(c, path):
        if all(v == D for v in c):
            out.append(path); return
        for x in range(n):
            if c[x] == Pn and all(c[y] == D for (y, z) in rel if z == x):
                c2 = c[:x] + (A,) + c[x + 1:]; go(c2, path + [c2])
            if c[x] == A:
                c2 = c[:x] + (D,) + c[x + 1:]; go(c2, path + [c2])
    go(start, [start])
    return out


def labelled_orders(n):
    res = set()
    for P in ps.all_posets(n):
        for p in itertools.permutations(range(n)):
            res.add(frozenset((p[a], p[b]) for (a, b) in P[1]))
    return res


def is_interval_rel(n, rel):
    return not any(True for _ in induced22(n, rel))


def poly(cs):
    k = {}
    for c in cs:
        a = sum(1 for v in c if v == A); k[a] = k.get(a, 0) + 1
    return tuple(k.get(i, 0) for i in range(max(k) + 1))


fails = []
stats = dict(squares=0, posets=0, runs_ok=0, union_ok=0, fibre_ok=0)
for n in range(0, 6):
    LO = labelled_orders(n) if n <= 5 else None
    for P in ps.all_posets(n):
        rel = set(P[1]); stats["posets"] += 1
        CP = cells(n, rel)
        for (a, b, c, d) in induced22(n, rel):
            P1 = closed(n, rel | {(a, d)}); P2 = closed(n, rel | {(c, b)})
            P12 = closed(n, rel | {(a, d), (c, b)})
            assert acyclic(n, P12)
            C1, C2, C12 = cells(n, P1), cells(n, P2), cells(n, P12)
            stats["squares"] += 1
            if not (C1 | C2 == CP and C1 & C2 == C12):
                fails.append(("square", P, (a, b, c, d)))
            # run level: every run lies wholly in C1 or in C2
            for r in runs(n, rel):
                if not (set(r) <= C1 or set(r) <= C2):
                    fails.append(("run", P, (a, b, c, d), r)); break
            else:
                stats["runs_ok"] += 1
        # straightening: Cell P = union of Cell Q over interval extensions Q of P
        ext = [Q for Q in LO if rel <= Q and is_interval_rel(n, Q)]
        U = set()
        for Q in ext:
            U |= cells(n, Q)
        if U != CP:
            fails.append(("union", P))
        else:
            stats["union_ok"] += 1
        # colimit: for each cell, the interval extensions containing it are connected under inclusion
        cq = {Q: cells(n, Q) for Q in ext}
        ok = True
        for cell in CP:
            F = [Q for Q in ext if cell in cq[Q]]
            seen = {F[0]}; todo = [F[0]]
            while todo:
                q = todo.pop()
                for r in F:
                    if r not in seen and (q <= r or r <= q):
                        seen.add(r); todo.append(r)
            if len(seen) != len(F):
                ok = False; fails.append(("fibre", P, cell)); break
        stats["fibre_ok"] += ok

print(stats)
print("fails:", fails[:5], len(fails))
# C-auto: cell polynomials of the pair
aa = ps.seq(ps.mk("a"), ps.mk("a"))
X = ps.par(ps.par(aa, aa), aa)
Y = ps.par(aa, ps.seq(ps.par(ps.mk("a"), ps.mk("a")), ps.par(ps.mk("a"), ps.mk("a"))))
print("C-auto cellpoly", poly(cells(6, set(X[1]))), poly(cells(6, set(Y[1]))))
# 2+2 itself: where do the two crossing maximal cells go
n = 4; rel = {(0, 1), (2, 3)}
m1 = (A, Pn, D, A); m2 = (D, A, A, Pn)
C1 = cells(4, closed(4, rel | {(0, 3)})); C2 = cells(4, closed(4, rel | {(2, 1)}))
print("2+2: m1 in C1,C2:", m1 in C1, m1 in C2, " m2 in C1,C2:", m2 in C1, m2 in C2)
