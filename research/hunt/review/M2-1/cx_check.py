"""M2-1 counterexample mode: exhaustive checks of Phi_N (counted linear extensions).
one label n<=5, two labels n<=4. Exact integer arithmetic, no sampling."""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps


def phi(P):
    return {"".join(w): c for w, c in ps.linear_extensions(P).items()}


def shuffle(u, v):
    out = defaultdict(int)
    n, m = len(u), len(v)
    for pos in itertools.combinations(range(n + m), n):
        s = set(pos); i = j = 0; w = []
        for k in range(n + m):
            if k in s: w.append(u[i]); i += 1
            else: w.append(v[j]); j += 1
        out["".join(w)] += 1
    return out


def shv(x, y):
    out = defaultdict(int)
    for u, a in x.items():
        for v, b in y.items():
            for w, c in shuffle(u, v).items():
                out[w] += a * b * c
    return {k: c for k, c in out.items() if c}


def decon(x):
    out = defaultdict(int)
    for w, c in x.items():
        for k in range(len(w) + 1):
            out[(w[:k], w[k:])] += c
    return dict(out)


def phi2(P):
    out = defaultdict(int)
    for (A, B), c in ps.delta(P).items():
        for u, a in phi(A).items():
            for v, b in phi(B).items():
                out[(u, v)] += c * a * b
    return dict(out)


def fz(d):
    return frozenset(d.items())


def splits(P):
    """set of (Phi(P|D), Phi(P|D^c)) over down-sets D (P17 Spl, as a set)"""
    return frozenset((fz(phi(A)), fz(phi(B))) for (A, B) in ps.delta(P))


def autoconc(P):
    s = set(P[1]); n = ps.size(P)
    return any(P[0][i] == P[0][j] and (i, j) not in s and (j, i) not in s
               for i in range(n) for j in range(i + 1, n))


def run(L, nmax):
    allp = {n: ps.all_posets(n, L) for n in range(nmax + 1)}
    # morphism: coproduct (with multiplicity) and product
    bad = 0; nco = npr = 0
    for n in range(nmax + 1):
        for P in allp[n]:
            nco += 1
            if phi2(P) != decon(phi(P)): bad += 1; print("COPROD FAIL", P)
    for n in range(nmax + 1):
        for k in range(n + 1):
            for P in allp[k]:
                for Q in allp[n - k]:
                    npr += 1
                    if phi(ps.par(P, Q)) != shv(phi(P), phi(Q)): bad += 1; print("PROD FAIL", P, Q)
    print(f"L={L} n<={nmax}: coproduct checked on {nco} posets, product on {npr} pairs, failures {bad}")
    # collisions
    tot_pairs = tot_fail = 0; nonauto_coll = 0; classes = 0
    for n in range(nmax + 1):
        groups = defaultdict(list)
        for P in allp[n]:
            groups[fz(phi(P))].append(P)
        for g in groups.values():
            if len(g) < 2: continue
            classes += 1
            for P, Q in itertools.combinations(g, 2):
                tot_pairs += 1
                if splits(P) != splits(Q): tot_fail += 1
                else: print("  RESUMABLE COLLISION", P, Q)
                if not autoconc(P) or not autoconc(Q):
                    nonauto_coll += 1; print("  NON-AUTO COLLISION", P, Q)
    print(f"  collision classes {classes}, colliding pairs {tot_pairs}, of which split sets differ {tot_fail}; "
          f"pairs with a non-autoconcurrent member {nonauto_coll}")
    return allp


a = run("a", 5)
run("ab", 4)

# controls
Np = ps.N(); print("C-N phi", phi(Np), "SP?", ps.is_sp(Np))
same = [P for P in a[4] if phi(P) == phi(Np)]; print("  4-elt posets with same phi as N:", len(same))
tt = ps.two_two(); print("  2+2 phi", phi(tt), "partners:", [P for P in a[4] if phi(P) == phi(tt)])
A, B = ps.c_auto(); print("C-auto", phi(A), phi(B))
V = ps.seq(ps.chain(1), ps.antichain(2)); Lm = ps.seq(ps.antichain(2), ps.chain(1))
print("V", phi(V), sorted(ps.delta(V).items())); print("Lam", phi(Lm), sorted(ps.delta(Lm).items()))
print("V splits == Lam splits?", splits(V) == splits(Lm))
x = ps.mk("aab", []);
P1 = ps.par(ps.chain(1), ps.seq(ps.chain(1), ps.chain(1, "b")))
P2 = ps.seq(ps.chain(1), ps.par(ps.chain(1), ps.chain(1, "b")))
print("item2 pair1", phi(P1), phi(P2))
