"""M1-1 shadow, part 2: (a) linear vs Boolean criteria on the same truncated classes (size <= 3);
(b) Boolean ladder partitions; (c) Boolean ABS maps vs the 2^{n-1} bound and the semiorder/IO rungs."""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/review/M1-1")
from shadow_check import PO, ALL, E, NAMED, analyse, hereditary, seq_closed, ps

# (a) linear criteria on truncated classes, sizes <= 3
def lin_tests(C, nmax):
    Cn = {n: [Q for Q in PO[n] if Q in C] for n in range(nmax + 1)}
    K = {n: ps.nullspace(PO[n], lambda P: {Q: ps.ext(P, Q) for Q in Cn[n]}) for n in range(nmax + 1)}
    def ev(v, Q):
        return sum(c * ps.ext(P, Q) for P, c in v.items())
    ideal = all(ev(ps.parv(k, {R: 1}), Q) == 0
                for a in range(nmax + 1) for k in K[a] for b in range(nmax - a + 1) for R in PO[b] for Q in Cn[a + b])
    def ev2(t, Q1, Q2):
        return sum(c * ps.ext(x, Q1) * ps.ext(y, Q2) for (x, y), c in t.items())
    coideal = all(ev2(ps.lin(ps.delta, k), Q1, Q2) == 0
                  for n in range(nmax + 1) for k in K[n] for a in range(n + 1) for Q1 in Cn[a] for Q2 in Cn[n - a])
    dims = [len(K[n]) for n in range(nmax + 1)]
    return ideal, coideal, dims

small = [P for n in range(4) for P in PO[n] if P != ps.EMPTY]
lin_bad = bool_bad_h = bool_bad_s = 0
ex_h = ex_s = None
for mask in range(1 << len(small)):
    C = {ps.EMPTY} | {small[i] for i in range(len(small)) if mask >> i & 1}
    h, s = hereditary(C), seq_closed(C, 3)
    li, lc, dims = lin_tests(C, 3)
    r, _ = analyse(C, 3)
    lin_bad += (li != h) + (lc != s) + (dims != [len(PO[n]) - sum(1 for Q in PO[n] if Q in C) for n in range(4)])
    if r["par-congruence"] and not h:
        bool_bad_h += 1
        if ex_h is None or len(C) < len(ex_h): ex_h = C
    if r["Delta-compat (vs CxC)"] and not s:
        bool_bad_s += 1
        if ex_s is None or len(C) < len(ex_s): ex_s = C
print("(a) size<=3, 256 classes: linear criteria/dim failures:", lin_bad)
print("    Boolean par-congruent but not hereditary:", bool_bad_h, " smallest:", sorted(ex_h, key=len))
print("    Boolean Delta-compatible but not ;-closed:", bool_bad_s, " smallest:", sorted(ex_s, key=len))

# (b) Boolean ladder partitions
parts = {}
for name in ["chains", "weak", "semi", "interval", "SP", "all"]:
    C = {P for P in ALL if NAMED[name](P)}
    _, up = analyse(C, 5)
    parts[name] = {n: {frozenset(P for P in PO[n] if up[P] == u) for u in set(up[P] for P in PO[n])} for n in range(6)}
print("(b) Boolean partitions equal weak vs semi, n<=5:", all(parts["weak"][n] == parts["semi"][n] for n in range(6)))
for name in ["weak", "interval", "SP"]:
    print("    nontrivial Boolean blocks,", name, "n=4:", [sorted(b) for b in parts[name][4] if len(b) > 1])

# (c) Boolean ABS: Psi_z(P) = {compositions alpha : exists downset chain with layer sizes alpha, all layers z-true}
def layers(P):
    n = ps.size(P)
    out = []
    def rec(D, comp, lay):
        if len(D) == n:
            out.append((tuple(comp), tuple(lay))); return
        for D2 in ps.downsets(P):
            if D < D2:
                L = ps.restrict(P, D2 - D)
                rec(D2, comp + [len(D2 - D)], lay + [L])
    rec(frozenset(), [], [])
    return out
LAY = {P: layers(P) for n in range(5) for P in PO[n]}
def comps(P):
    """connected components of P as posets"""
    n = ps.size(P); adj = {i: set() for i in range(n)}
    for a, b in P[1]: adj[a].add(b); adj[b].add(a)
    seen, out = set(), []
    for v in range(n):
        if v in seen: continue
        st, comp = [v], {v}
        while st:
            u = st.pop()
            for w in adj[u] - comp: comp.add(w); st.append(w)
        seen |= comp; out.append(ps.restrict(P, comp))
    return out
conn = [P for n in range(1, 5) for P in PO[n] if ps.is_connected(P)]
print("(c) connected posets size<=4:", len(conn), "-> Boolean characters:", 2 ** len(conn))
COMP = {P: comps(P) for n in range(1, 5) for P in PO[n]}
semi4 = parts["semi"][4]; io4 = parts["interval"][4]
def refines(psi, part):
    blk = {P: b for b in part for P in b}
    return all(blk[P] == blk[P2] for P, P2 in itertools.combinations(PO[4], 2) if psi[P] == psi[P2])
best = 0; n_semi = n_io = n_inj = 0
for mask in range(1 << len(conn)):
    zc = {conn[i]: bool(mask >> i & 1) for i in range(len(conn))}
    z = lambda L: all(zc[c] for c in COMP[L])
    psi = {P: frozenset(c for c, lay in LAY[P] if all(z(L) for L in lay)) for P in PO[4]}
    k = len(set(psi.values()))
    best = max(best, k)
    n_semi += refines(psi, semi4); n_io += refines(psi, io4); n_inj += (k == len(PO[4]))
print("    max #distinct Boolean-ABS images at n=4 over all Boolean characters:", best, "(linear bound 2^3 = 8)")
print("    characters whose n=4 fibres refine Boolean ~semi:", n_semi, "; ~IO:", n_io, "; injective:", n_inj)
anti = {P: frozenset(c for c, lay in LAY[P] if all(ps.is_antichain(L) for L in lay)) for P in PO[4]}
print("    zeta = antichain: n=4 images", len(set(anti.values())), "; refines ~semi:", refines(anti, semi4))
