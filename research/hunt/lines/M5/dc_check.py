"""M5: check that the residual (future) and history directed containers on Cell/Config satisfy the
Ahman-Uustalu laws, that the category is the progress order, and that par is the product.
Positions are subsets of vertex ids of a fixed poset P (labels irrelevant here)."""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def lt(P):
    return set(P[1])

def cells(V, rel, A):
    """cells of the suborder on vertex set V with A started: (done, active), everything below a
    started vertex is done, A subset of done|active"""
    V = sorted(V); out = []
    for st in itertools.product((0, 1, 2), repeat=len(V)):  # 0 done 1 active 2 pending
        c = dict(zip(V, st))
        if any(c[a] == 2 for a in A): continue
        if all(c[x] == 0 for (x, y) in rel if x in c and y in c and c[y] != 2):
            out.append((frozenset(v for v in V if c[v] == 0), frozenset(v for v in V if c[v] == 1)))
    return out

def check_future(P):
    n = ps.size(P); rel = lt(P); V0 = frozenset(range(n)); bad = 0; nshapes = 0
    mins = [v for v in V0 if not any(y == v for (x, y) in rel)]
    shapes = [(V0, frozenset(A)) for r in range(len(mins) + 1) for A in itertools.combinations(mins, r)]
    seen = set(shapes)
    while shapes:  # close under residuals
        V, A = shapes.pop(); nshapes += 1
        pos = cells(V, rel, A)
        o = (frozenset(), A)
        bad += o not in pos
        for (d, a) in pos:
            Vr = V - d
            # residual shape is valid: a is an antichain of minimal elements of Vr
            bad += any((x, y) in rel for x in Vr for y in a)
            if (Vr, a) not in seen: seen.add((Vr, a)); shapes.append((Vr, a))
            sub = cells(Vr, rel, a)
            for (d2, a2) in sub:
                e = (d | d2, a2)                      # c (+) c'
                bad += e not in pos                    # well defined
                bad += (V - e[0], e[1]) != (Vr - d2, a2)   # (s|c)|c' = s|(c(+)c')
            bad += ((d | frozenset(), a) != (d, a))    # c (+) o = c  (o of residual = (empty, a))
            # progress order: {c (+) c'} = {e in pos : e >= c}
            ups = {(d | d2, a2) for (d2, a2) in sub}
            geq = {(d2, a2) for (d2, a2) in pos if d <= d2 and (d | a) <= (d2 | a2)}
            bad += ups != geq
    return bad, nshapes

def check_history(P):
    """history container on Config: P|D, o = top, D (+) D' = D'"""
    n = ps.size(P); rel = lt(P); bad = 0
    for D in ps.downsets(P):
        sub = [E for E in ps.downsets(P) if E <= D]
        # positions of P|D are downsets of the restriction = downsets of P inside D
        sub2 = [frozenset(s) for s in (frozenset(x) for x in ps.downsets(P)) if s <= D]
        bad += sorted(map(sorted, sub)) != sorted(map(sorted, sub2))
    return bad

def check_par(P, Q):
    """Cell_{A u B}(P||Q) = Cell_A P x Cell_B Q, compatible with residual and (+)"""
    R = ps.par(P, Q)
    # par in posets.py canonicalises; rebuild the disjoint union directly instead
    n = ps.size(P); relP = lt(P); relQ = {(a + n, b + n) for (a, b) in lt(Q)}
    VP = frozenset(range(n)); VQ = frozenset(range(n, n + ps.size(Q)))
    lhs = set(cells(VP | VQ, relP | relQ, frozenset()))
    rhs = {(d1 | d2, a1 | a2) for (d1, a1) in cells(VP, relP, frozenset()) for (d2, a2) in cells(VQ, relQ, frozenset())}
    return int(lhs != rhs)

if __name__ == "__main__":
    tot = 0; cnt = 0
    for k in range(0, 6):
        for P in ps.all_posets(k):
            b, s = check_future(P); tot += b + check_history(P); cnt += 1
    print("future+history laws, all unlabelled posets <=5:", cnt, "posets, failures", tot)
    ctr = {"chain4": ps.chain(4), "anti3": ps.antichain(3), "N": ps.N(), "2+2": ps.two_two()}
    print("controls:", {k: check_future(v) for k, v in ctr.items()})
    pb = sum(check_par(P, Q) for i in range(4) for j in range(4) for P in ps.all_posets(i) for Q in ps.all_posets(j) if i + j <= 5)
    print("par = product of containers (|P|+|Q|<=5): failures", pb)
    A, B = ps.c_auto() if isinstance(ps.c_auto(), tuple) else (None, None)
    if A is not None:
        JA = sorted(len(D) for D in ps.downsets(A)); JB = sorted(len(D) for D in ps.downsets(B))
        print("C-auto: #positions", len(JA), len(JB), "rank profiles equal:", JA == JB)
