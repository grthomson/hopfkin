"""G2 checks: status structures as time-window families; kernels of their state characters.
A status structure G = (statuses, R). States of P = maps f with x<y => R(fx, fy).
Weighted character chi_G(P) = sum over states of prod_x y_{f(x)}  (kept as fibre-count monomials).
Window family: statuses = windows (l, r), l <= r, R(I, J) iff r_I <= l_J (loop iff l == r)."""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from collections import Counter


def homs(P, m, R):
    n = ps.size(P)
    below = [[a for (a, b) in P[1] if b == v] for v in range(n)]
    above = [[b for (a, b) in P[1] if a == v] for v in range(n)]
    f = [None] * n
    def rec(v):
        if v == n:
            yield tuple(f); return
        for s in range(m):
            if all(f[a] is None or (f[a], s) in R for a in below[v]) and \
               all(f[b] is None or (s, f[b]) in R for b in above[v]):
                f[v] = s; yield from rec(v + 1); f[v] = None
    yield from rec(0)


def chi(P, m, R, weighted=True):
    c = Counter()
    for f in homs(P, m, R):
        key = tuple(sorted(Counter(f).items())) if weighted else ()
        c[key] += 1
    return c


def good_relations(m):
    """R on chain 0<..<m-1: R(s,t) iff t >= phi(s), phi monotone, phi(s) >= s, phi(s) in s..m (m = never)"""
    out = []
    for phi in itertools.product(range(m + 1), repeat=m):
        if all(phi[s] >= s for s in range(m)) and all(phi[s] <= phi[s + 1] for s in range(m - 1)):
            out.append(frozenset((s, t) for s in range(m) for t in range(m) if t >= phi[s]))
    return out


def is_good(m, R):
    return all(s <= t for (s, t) in R) and all((a, b) in R for (s, t) in R
                                                for a in range(s + 1) for b in range(t, m))


def windows(W):
    return frozenset((i, j) for i, I in enumerate(W) for j, J in enumerate(W) if I[1] <= J[0])


def int_family(k):
    """all nondegenerate integer windows [l, r+1) inside [0, k): the ST structure Int_k"""
    return [(l, r + 1) for l in range(k) for r in range(l, k)]


def kernel_dim(n, structs, weighted=True):
    Ps = ps.all_posets(n)
    vecs = []
    for P in Ps:
        v = {}
        for i, (m, R) in enumerate(structs):
            for key, c in chi(P, m, R, weighted).items():
                v[(i, key)] = c
        vecs.append(v)
    return len(Ps) - ps.rank(vecs)


if __name__ == "__main__":
    # 1. good relations: phi-parametrisation = definition of Good; Catalan(m+1)
    for m in range(1, 6):
        allR = [frozenset(p for p, b in zip([(s, t) for s in range(m) for t in range(m)], bits) if b)
                for bits in itertools.product([0, 1], repeat=m * m)] if m <= 3 else None
        g = good_relations(m)
        ok = allR is None or set(g) == {R for R in allR if is_good(m, R)}
        print("m", m, "#good", len(g), "phi-param = Good:", ok if allR else "n/a")
    # 2. each good R is a proper window family: l_s = s, r_s = s if phi(s)=s else phi(s)-1/2
    allok = True
    for m in range(1, 6):
        for R in good_relations(m):
            phi = [min([t for t in range(m) if (s, t) in R] + [m]) for s in range(m)]
            W = [(s, s if phi[s] == s else (phi[s] - 0.5 if phi[s] < m else 10 ** 6)) for s in range(m)]
            allok &= windows(W) == R
    print("good R == proper window family (m<=5):", allok)
    # 3. kernels
    goodS = [(m, R) for m in range(1, 6) for R in good_relations(m)]
    semi = lambda P: ps.is_interval(P) and (ps.size(P) < 4 or not ps._has_induced(P, 4, [(0, 1), (1, 2), (0, 2)]))
    for n in range(0, 6):
        Ps = ps.all_posets(n)
        nIO = sum(ps.is_interval(P) for P in Ps); nSO = sum(semi(P) for P in Ps)
        kg = kernel_dim(n, goodS)
        intS = [(len(W), windows(W)) for k in range(1, min(2 * n, 6) + 1) for W in [int_family(k)]] or [(1, frozenset())]
        ki = kernel_dim(n, intS) if n <= 4 else 'skip'
        kiu = kernel_dim(n, intS, weighted=False) if n <= 4 else 'skip'
        print(f"n={n} posets={len(Ps)} IO={nIO} semi={nSO} | ker good(w)={kg} ker Int(w)={ki} ker Int(unw)={kiu}")
