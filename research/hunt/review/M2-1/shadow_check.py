"""M2-1 shadow check: Boolean (set-level) shadow of Lin / Phi_N, exhaustive.
Unlabelled (one label) n<=5, two labels n<=4, plus controls. No sampling."""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def phiN(P):
    return tuple(sorted(ps.linear_extensions(P).items()))

def phiB(P):
    return frozenset(ps.linear_extensions(P))

def splits(P, phi):
    n = ps.size(P)
    return frozenset((phi(ps.restrict(P, D)), phi(ps.restrict(P, set(range(n)) - D))) for D in ps.downsets(P))

def shuffles(u, v):
    if not u: return {v}
    if not v: return {u}
    return {(u[0],) + w for w in shuffles(u[1:], v)} | {(v[0],) + w for w in shuffles(u, v[1:])}

def autoconc(P):
    r = set(P[1]); n = ps.size(P)
    return any(P[0][i] == P[0][j] and (i, j) not in r and (j, i) not in r for i in range(n) for j in range(i + 1, n))

def universe(L, nmax):
    return [P for n in range(nmax + 1) for P in ps.all_posets(n, L) if n == 0 or len(set(P[0])) >= 1]

# ---- item 1, set level: Phi_B(P||Q) = Phi_B(P) shuffle Phi_B(Q);  deconcat(Phi_B(P)) = U_D Phi_B(P|D) x Phi_B(P|D^c)
def item1(U, nmax):
    bad = 0; cnt = 0
    for P in U:
        n = ps.size(P)
        lhs = {(w[:k], w[k:]) for w in phiB(P) for k in range(n + 1)}
        rhs = set()
        for D in ps.downsets(P):
            for u in phiB(ps.restrict(P, D)):
                for v in phiB(ps.restrict(P, set(range(n)) - D)):
                    rhs.add((u, v))
        cnt += 1; bad += lhs != rhs
    pb = 0; pc = 0
    for P in U:
        for Q in U:
            if ps.size(P) + ps.size(Q) > nmax: continue
            sh = set()
            for u in phiB(P):
                for v in phiB(Q):
                    sh |= shuffles(u, v)
            pc += 1; pb += sh != set(phiB(ps.par(P, Q)))
    return cnt, bad, pc, pb

def classes(U, phi):
    c = defaultdict(list)
    for P in U: c[phi(P)].append(P)
    return [v for v in c.values() if len(v) > 1]

def resum_report(U, phi, name):
    cl = classes(U, phi)
    pairs = [(P, Q) for v in cl for P, Q in itertools.combinations(v, 2)]
    fails = [(P, Q) for P, Q in pairs if splits(P, phi) != splits(Q, phi)]
    print(f"  {name}: collision classes {len(cl)}, colliding pairs {len(pairs)}, pairs with differing split sets {len(fails)}")
    return cl, pairs, fails

for L, nmax in (("a", 5), ("ab", 4)):
    U = [P for n in range(nmax + 1) for P in ps.all_posets(n, L)]
    print(f"== labels {L!r}, n<={nmax}: {len(U)} posets (incl. empty)")
    print("  item1 set-level (coproduct checked, bad; product pairs checked, bad):", item1(U, nmax))
    resum_report(U, phiN, "Phi_N")
    resum_report(U, phiB, "Phi_B")
    UA = [P for P in U if not autoconc(P)]
    print(f"  no-autoconcurrency subset {len(UA)}: Phi_N classes {len(classes(UA, phiN))}, Phi_B classes {len(classes(UA, phiB))}")
    if L == "ab":
        # restrict to posets using both labels or any? report also pairs among size n only (Phi determines n anyway)
        pass

# ---- controls
a2, b1 = ps.antichain(2), ps.chain(1, "b")
x1 = ps.par(ps.chain(1), ps.seq(ps.chain(1), b1))
x2 = ps.seq(ps.chain(1), ps.par(ps.chain(1), b1))
print("item2 pair1 Phi_N:", phiN(x1), phiN(x2), " Phi_B equal:", phiB(x1) == phiB(x2))
A, B = ps.c_auto()
print("C-auto Phi_N:", phiN(A), phiN(B), " Phi_B equal:", phiB(A) == phiB(B))
V = ps.seq(ps.chain(1), a2); Lam = ps.seq(a2, ps.chain(1))
print("V/Lambda Phi_N equal:", phiN(V) == phiN(Lam), " N-splits equal:", splits(V, phiN) == splits(Lam, phiN),
      " B-splits equal:", splits(V, phiB) == splits(Lam, phiB))
print("C-N:", phiN(ps.N()), " 2+2:", phiN(ps.two_two()))
for name, P in (("chain4", ps.chain(4)), ("antichain4", ps.antichain(4))):
    print(name, phiN(P), phiB(P))
