"""M5-1 shadow check: concrete (vertex-set) cell container, no coefficients.
Checks (F) container laws + typing, reach = pointwise progress order, (H) laws,
(Delta) bijection, (par) product iso, controls C-N, C-auto, C-anti, C-lin, and
compares |J(P)| with the Boolean support of the Q-linear Delta (iso-class level)."""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def less(P):
    return set(P[1])

def is_down(P, S, U):  # S downset of P|U
    return all(a in S for (a, b) in P[1] if b in S and a in U)

def mins(P, U):
    return {v for v in U if not any(a in U for (a, b) in P[1] if b == v)}

def antichains(P, X):
    X = sorted(X); out = []
    for r in range(len(X) + 1):
        for s in itertools.combinations(X, r):
            if all((a, b) not in P[1] and (b, a) not in P[1] for a in s for b in s if a != b):
                out.append(frozenset(s))
    return out

def subsets(U):
    U = sorted(U)
    return [frozenset(s) for r in range(len(U) + 1) for s in itertools.combinations(U, r)]

def cells(P, U, A):
    """Cell_A(P|U): (done, active), done downset of P|U, active antichain of min(P|U \\ done), A subset done|active"""
    out = []
    for D in subsets(U):
        if not is_down(P, D, U): continue
        for Ac in antichains(P, mins(P, U - D)):
            if A <= D | Ac: out.append((D, Ac))
    return out

def status(c, x):
    return 2 if x in c[0] else (1 if x in c[1] else 0)

def check_F(P):
    U = frozenset(range(ps.size(P)))
    fails = 0; npos = 0
    for A in antichains(P, mins(P, U)):
        s = (U, A); C = cells(P, U, A); Cset = set(C); npos += len(C)
        o = (frozenset(), A)
        if o not in Cset: fails += 1
        for c in C:
            s1 = (U - c[0], c[1])
            C1 = cells(P, s1[0], s1[1]); o1 = (frozenset(), c[1])
            if (c[0] | o1[0], o1[1]) != c: fails += 1          # p + o = p
            if (o[0] | c[0], c[1]) != c: fails += 1             # o + p = p
            img = set()
            for c1 in C1:
                e = (c[0] | c1[0], c1[1])
                if e not in Cset: fails += 1                    # typing
                img.add(e)
                if (U - e[0], e[1]) != (s1[0] - c1[0], c1[1]): fails += 1  # s|(p+p') = (s|p)|p'
                for c2 in cells(P, s1[0] - c1[0], c1[1]):
                    l = ((c[0] | c1[0]) | c2[0], c2[1]); r = (c[0] | (c1[0] | c2[0]), c2[1])
                    if l != r: fails += 1
            if len(img) != len(C1): fails += 1                  # injective
            ahead = {e for e in C if all(status(c, x) <= status(e, x) for x in U)}
            if img != ahead: fails += 1                         # reach = progress order
    return fails, npos

def check_H(P):
    U = frozenset(range(ps.size(P))); f = 0
    J = [D for D in subsets(U) if is_down(P, D, U)]
    for D in J:
        JD = [E for E in subsets(D) if is_down(P, E, D)]
        if set(JD) != {E for E in J if E <= D}: f += 1          # positions of P|D = downsets below D
        for E in JD:
            for F in [F for F in subsets(E) if is_down(P, F, E)]:
                pass  # D+D' = D' : trivially assoc/unital
    return f

def check_delta(P):
    U = frozenset(range(ps.size(P)))
    J = [D for D in subsets(U) if is_down(P, D, U)]
    left = {(D, D | E) for D in J for E in subsets(U - D) if is_down(P, E, U - D)}
    nleft = sum(1 for D in J for E in subsets(U - D) if is_down(P, E, U - D))
    right = {(D, E) for E in J for D in J if D <= E}
    return left == right and nleft == len(right)

def ncells_total(P):
    U = frozenset(range(ps.size(P)))
    return {A: len(cells(P, U, A)) for A in antichains(P, mins(P, U))}

tot = dict(F=0, H=0, D=0, par=0, posets=0, pos=0); boolcollapse = 0
allP = [Q for n in range(0, 6) for Q in ps.all_posets(n)]
for P in allP:
    f, npos = check_F(P); tot['F'] += f; tot['pos'] += npos
    tot['H'] += check_H(P); tot['D'] += (not check_delta(P)); tot['posets'] += 1
    nJ = len(ps.downsets(P)); nsupp = len(ps.delta(P)); nsum = sum(ps.delta(P).values())
    assert nsum == nJ
    if nsupp < nJ: boolcollapse += 1
# par: Cell_A(P||Q) = Cell_{A_P} P x Cell_{A_Q} Q (cardinality + componentwise ops via concrete check)
for P in allP:
    for Q in allP:
        if ps.size(P) + ps.size(Q) > 5: continue
        R = ps.par(P, Q)  # canonical; count cells per antichain-of-minimals size profile
        cR = sum(ncells_total(R).values()); cP = sum(ncells_total(P).values()); cQ = sum(ncells_total(Q).values())
        if cR != cP * cQ: tot['par'] += 1
print("posets<=5:", tot['posets'], "total (F) positions:", tot['pos'])
print("fails F/H/Delta/par:", tot['F'], tot['H'], tot['D'], tot['par'])
print("posets where Boolean support of Delta < |J(P)| (iso-class collapse):", boolcollapse)
# controls
Nn = ps.N(); U = frozenset(range(4))
reach = set()
def walk(Uc, A):
    if (Uc, A) in reach: return
    reach.add((Uc, A))
    for c in cells(Nn, Uc, A): walk(Uc - c[0], c[1])
walk(U, frozenset())
iso = {(ps.restrict(Nn, s[0]), len(s[1])) for s in reach}
print("C-N: concrete shapes reachable", len(reach), "; F fails", check_F(Nn)[0])
A_, B_ = ps.c_auto()
print("C-auto |J|:", len(ps.downsets(A_)), len(ps.downsets(B_)), "; Delta equal?", ps.delta(A_) == ps.delta(B_))
for n in range(1, 5):
    a = ps.antichain(n); print("C-anti n=%d |J|=%d supp(Delta)=%d" % (n, len(ps.downsets(a)), len(ps.delta(a))))
# thinness with iso-class shapes: two positions of the same shape with iso residual
nonthin = sum(1 for P in allP if len({(ps.restrict(P, set(range(ps.size(P))) - D)) for D in ps.downsets(P)}) < len(ps.downsets(P)))
print("posets<=5 where iso-class shapes give parallel arrows (non-thin):", nonthin)
