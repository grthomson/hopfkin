r"""S3 check: keyed (distinct keys) poset coalgebra, Delta(P) = sum_{D in J(P)} P|D (x) P|D^c.
Gamma(P) = sum_{T in J(P)} grow^r_T(P): a new task r with an unknown (dynamic) dependency set.

Checks, on one labelling of every unlabelled poset with <= 4 elements plus the controls:
 (1) defect identity:  Delta Gamma - (Gamma (x) id) Delta - (id (x) Gamma) Delta
        = sum_{D, T'} (m_P(D,T') - 1) P|D (x) grow_{T'}(P|D^c),
     m_P(D,T') = #{T0 in J(P|D) : T0 contains D n down(T')}; all coefficients >= 0.
 (2) set-level shadow: supports of LHS and RHS agree (Gamma is a relational coderivation).
 (3) marked law (configGrow at coalgebra level), for every fixed T in J(P):
        Delta grow_T(P) = sum_D P|D (x) grow_{T\D}(P|D^c) + sum_{D >= T} grow_T(P|D) (x) P|D^c,
     exactly (multiplicity one), i.e. Delta G = (F (x) G + G (x) F_0) Delta_m.
 (4) B+ (T = P only) has zero defect (cocycle), and T = {} only has zero defect (coderivation).
Keyed posets are compared as labelled structures: no isomorphism classes are needed.
"""
import itertools
from collections import Counter

R = 'r'

def tclose(rel):
    r = set(rel)
    while True:
        add = {(a, d) for (a, b) in r for (c, d) in r if b == c} - r
        if not add:
            return frozenset(r)
        r |= add

def mk(elems, rel):
    return (frozenset(elems), tclose(rel))

def downsets(P):
    E, rel = P
    E = sorted(E, key=str)
    out = []
    for bits in range(1 << len(E)):
        S = frozenset(e for i, e in enumerate(E) if bits >> i & 1)
        if all(a in S for (a, b) in rel if b in S):
            out.append(S)
    return out

def restrict(P, S):
    E, rel = P
    return (frozenset(S), frozenset((a, b) for (a, b) in rel if a in S and b in S))

def grow(P, T):
    E, rel = P
    return (E | {R}, tclose(set(rel) | {(t, R) for t in T}))

def delta(P):
    E, _ = P
    return Counter({(restrict(P, D), restrict(P, E - D)): 1 for D in downsets(P)})

def down(P, S):
    E, rel = P
    return set(S) | {a for (a, b) in rel if b in S}

def gamma(P, family=None):
    c = Counter()
    for T in downsets(P):
        if family is None or family(P, T):
            c[grow(P, T)] += 1
    return c

def tensor_apply_left(op, X):
    out = Counter()
    for (L, Rt), m in X.items():
        for G, c in op(L).items():
            out[(G, Rt)] += m * c
    return out

def tensor_apply_right(op, X):
    out = Counter()
    for (L, Rt), m in X.items():
        for G, c in op(Rt).items():
            out[(L, G)] += m * c
    return out

def delta_lin(X):
    out = Counter()
    for G, c in X.items():
        for k, m in delta(G).items():
            out[k] += c * m
    return out

def sub(A, B):
    out = Counter(A)
    for k, v in B.items():
        out[k] -= v
    return {k: v for k, v in out.items() if v != 0}

def check(name, P, verbose=False):
    E, rel = P
    G = gamma(P)
    lhs = delta_lin(G)
    dP = delta(P)
    rhs = tensor_apply_left(gamma, dP) + tensor_apply_right(gamma, dP)
    defect = sub(lhs, rhs)
    # predicted defect
    pred = Counter()
    for D in downsets(P):
        PD, PC = restrict(P, D), restrict(P, E - D)
        for Tp in downsets(PC):
            need = down(P, Tp) & D
            m = sum(1 for T0 in downsets(PD) if need <= T0)
            if m - 1:
                pred[(PD, grow(PC, Tp))] += m - 1
    ok1 = defect == {k: v for k, v in pred.items() if v}
    nonneg = all(v > 0 for v in defect.values())
    ok2 = set(k for k, v in lhs.items() if v) == set(k for k, v in rhs.items() if v)
    # (3) marked law for each T
    ok3 = True
    for T in downsets(P):
        L = delta(grow(P, T))
        pr = Counter()
        for D in downsets(P):
            pr[(restrict(P, D), grow(restrict(P, E - D), T - D))] += 1
            if T <= D:
                pr[(grow(restrict(P, D), T), restrict(P, E - D))] += 1
        if L != pr:
            ok3 = False
    # (4) B+ cocycle and T={} coderivation exact
    bplus = lambda Q: gamma(Q, lambda Q_, T: T == Q_[0])
    lpt = lambda Q: gamma(Q, lambda Q_, T: not T)
    EMPTY = (frozenset(), frozenset())
    l4 = delta_lin(bplus(P))
    r4 = Counter({(g, EMPTY): c for g, c in bplus(P).items()}) + tensor_apply_right(bplus, dP)
    ok4a = not sub(l4, r4)
    l5 = delta_lin(lpt(P))
    r5 = tensor_apply_left(lpt, dP) + tensor_apply_right(lpt, dP)
    ok4b = not sub(l5, r5)
    mass = sum(defect.values())
    print(f"{name:28s} |P|={len(E)} J={len(downsets(P)):3d} defect==pred:{ok1} nonneg:{nonneg} "
          f"supports_equal:{ok2} marked_exact:{ok3} B+cocycle:{ok4a} isolated_coder:{ok4b} defect_mass={mass}")
    return ok1 and nonneg and ok2 and ok3 and ok4a and ok4b

def unlabelled_upto(N):
    seen = set()
    out = []
    for n in range(N + 1):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for bits in range(1 << len(pairs)):
            rel = frozenset(p for k, p in enumerate(pairs) if bits >> k & 1)
            if tclose(rel) != rel:
                continue
            key = min(tuple(sorted((pm[a], pm[b]) for (a, b) in rel))
                      for pm in itertools.permutations(range(n)))
            if (n, key) in seen:
                continue
            seen.add((n, key))
            out.append(mk(range(n), rel))
    return out

if __name__ == '__main__':
    allok = True
    ctrl = {
        'C-lin chain 4': mk(range(4), [(0, 1), (1, 2), (2, 3)]),
        'C-anti antichain 4': mk(range(4), []),
        'C-N  a<b,c<b,c<d': mk('abcd', [('a', 'b'), ('c', 'b'), ('c', 'd')]),
        'C-root B+(a||b) (top r0)': mk(['a', 'b', 'x'], [('a', 'x'), ('b', 'x')]),
        'C-auto 3x(a;a)': mk(range(6), [(0, 1), (2, 3), (4, 5)]),
        'C-auto (a;a)||(2;2)': mk(range(6), [(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)]),
    }
    for name, P in ctrl.items():
        allok &= check(name, P)
    ps = unlabelled_upto(4)
    res = [check(f"poset#{i}", P) for i, P in enumerate(ps)]
    allok &= all(res)
    print(f"unlabelled posets checked: {len(ps)}; all checks pass: {allok}")
