"""S1 checks: the coarsening (extraction-contraction) coproduct delta on finite posets,
its cointeraction with the checkpoint coproduct Delta, and consequences for characters.

Posets: (n, rel) with rel a frozenset of strict pairs (i, j), i < j in the order, transitively closed.
Admissible equivalence ~ on P: every class induces a connected suborder, and P/~ is acyclic
(then P/~ is again a strict order; convexity of classes follows, asserted below).
  delta(P)   = sum_~ P/~ (x) P|~        (P|~ = disjoint union of the classes, as induced suborders)
  Delta(P)   = sum_{D in Config P} P|D (x) P|D^c
Exact set-level / polynomial identities only; all posets with <= 5 elements plus named controls.
No random testing.  Run: python s1_check.py
"""
import itertools
from collections import Counter
from functools import lru_cache

# ---------------------------------------------------------------- posets

def close(n, rel):
    r = set(rel)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(r):
            for (c, d) in list(r):
                if b == c and (a, d) not in r:
                    r.add((a, d)); changed = True
    return frozenset(r)

@lru_cache(maxsize=None)
def canon(n, rel):
    best = None
    for p in itertools.permutations(range(n)):
        t = tuple(sorted((p[i], p[j]) for (i, j) in rel))
        if best is None or t < best:
            best = t
    return (n, best)

def key(P):
    return canon(P[0], frozenset(P[1]))

def restrict(P, xs):
    n, rel = P
    xs = sorted(xs)
    ix = {x: k for k, x in enumerate(xs)}
    return (len(xs), frozenset((ix[i], ix[j]) for (i, j) in rel if i in ix and j in ix))

def configs(P):
    n, rel = P
    out = []
    for m in range(1 << n):
        d = {i for i in range(n) if m >> i & 1}
        if all(i in d for (i, j) in rel if j in d):
            out.append(frozenset(d))
    return out

def dunion(P, Q):
    (n, r), (m, q) = P, Q
    return (n + m, frozenset(r) | frozenset((i + n, j + n) for (i, j) in q))

def seq(P, Q):
    (n, r), (m, q) = P, Q
    return (n + m, frozenset(r) | frozenset((i + n, j + n) for (i, j) in q)
            | frozenset((i, j + n) for i in range(n) for j in range(m)))

def components(P):
    n, rel = P
    comp = list(range(n))
    def f(x):
        while comp[x] != x:
            x = comp[x]
        return x
    for (i, j) in rel:
        comp[f(i)] = f(j)
    groups = {}
    for i in range(n):
        groups.setdefault(f(i), []).append(i)
    return list(groups.values())

def is_connected(P):
    return P[0] > 0 and len(components(P)) == 1

def set_partitions(xs):
    if not xs:
        yield []
        return
    x, rest = xs[0], xs[1:]
    for k in range(len(rest) + 1):
        for comb in itertools.combinations(rest, k):
            remaining = [y for y in rest if y not in comb]
            for p in set_partitions(remaining):
                yield [[x] + list(comb)] + p

def quotient(P, blocks):
    n, rel = P
    cl = {x: c for c, b in enumerate(blocks) for x in b}
    q = close(len(blocks), {(cl[i], cl[j]) for (i, j) in rel if cl[i] != cl[j]})
    if any(a == b for (a, b) in q):
        return None
    return (len(blocks), q)

def inside(P, blocks):
    n, rel = P
    cl = {x: c for c, b in enumerate(blocks) for x in b}
    return (n, frozenset((i, j) for (i, j) in rel if cl[i] == cl[j]))

def convex(P, b):
    n, rel = P
    return all(y in b for x in b for z in b for y in range(n) if (x, y) in rel and (y, z) in rel)

def is_module(P, b):
    n, rel = P
    return all(((x, a) in rel) == ((x, a2) in rel) and ((a, x) in rel) == ((a2, x) in rel)
               for a in b for a2 in b for x in range(n) if x not in b)

def adm(P, kind="conv"):
    """admissible partitions: kind 'conv' = connected classes + acyclic quotient;
    'cmod' = connected modules + acyclic quotient"""
    out = []
    for blocks in set_partitions(list(range(P[0]))):
        if not all(is_connected(restrict(P, b)) for b in blocks):
            continue
        if kind == "cmod" and not all(is_module(P, b) for b in blocks):
            continue
        Q = quotient(P, blocks)
        if Q is None:
            continue
        if kind == "conv":
            assert all(convex(P, b) for b in blocks)  # convexity follows from acyclicity
        out.append((blocks, Q))
    return out

def all_posets(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = {}
    for m in range(1 << len(pairs)):
        rel = frozenset(pairs[k] for k in range(len(pairs)) if m >> k & 1)
        if close(n, rel) != rel:
            continue
        k = canon(n, rel)
        if k not in seen:
            seen[k] = (n, rel)
    return list(seen.values())

POSETS = [P for n in range(0, 6) for P in all_posets(n)]

def n_free(P):
    n, rel = P
    lt = lambda a, b: (a, b) in rel
    inc = lambda a, b: a != b and not lt(a, b) and not lt(b, a)
    for a, b, c, d in itertools.permutations(range(n), 4):
        if lt(a, c) and lt(b, c) and lt(b, d) and inc(a, b) and inc(c, d) and inc(a, d):
            return False
    return True

# ---------------------------------------------------------------- linear algebra on H
# element of H = dict key(P) -> coefficient; product = disjoint union.

def h_mul(x, y):
    out = Counter()
    for a, ca in x.items():
        for b, cb in y.items():
            out[key(dunion(a, b))] += ca * cb
    return {k: v for k, v in out.items() if v}

@lru_cache(maxsize=None)
def antipode_rec(k):
    """S(P) = - sum_{D != P} S(P|D) . P|D^c  (from m(S x id)Delta = eta eps)"""
    P = (k[0], frozenset(k[1]))
    if P[0] == 0:
        return ((key(P), 1),)
    acc = Counter()
    full = frozenset(range(P[0]))
    for D in configs(P):
        if D == full:
            continue
        s = dict(antipode_rec(key(restrict(P, D))))
        rest = {key(restrict(P, full - D)): 1}
        for kk, v in h_mul(s, rest).items():
            acc[kk] -= v
    return tuple(sorted((kk, v) for kk, v in acc.items() if v))

def antipode_formula(P):
    acc = Counter()
    for blocks, Q in adm(P):
        acc[key(inside(P, blocks))] += (-1) ** len(blocks)
    return tuple(sorted((kk, v) for kk, v in acc.items() if v))

# ---------------------------------------------------------------- polynomials (dict monomial -> int)
# a monomial is a sorted tuple of variable names.

def p_mul(x, y):
    out = Counter()
    for a, ca in x.items():
        for b, cb in y.items():
            out[tuple(sorted(a + b))] += ca * cb
    return {k: v for k, v in out.items() if v}

def p_add(x, y, s=1):
    out = Counter(x)
    for k, v in y.items():
        out[k] += s * v
    return {k: v for k, v in out.items() if v}

ONE = {(): 1}

def generic_char(tag):
    """character with one free variable per connected iso class: tag:key(component)"""
    def f(P):
        mono = tuple(sorted(f"{tag}{key(restrict(P, c))}" for c in components(P)))
        return {mono: 1}
    return f

def conv(f, g):
    def h(P):
        full = frozenset(range(P[0]))
        acc = {}
        for D in configs(P):
            acc = p_add(acc, p_mul(f(restrict(P, D)), g(restrict(P, full - D))))
        return acc
    return h

def act(f, lam):
    """(f |> lam)(P) = sum_~ f(P/~) lam(P|~)"""
    def h(P):
        acc = {}
        for blocks, Q in adm(P):
            acc = p_add(acc, p_mul(f(Q), lam(inside(P, blocks))))
        return acc
    return h

# ---------------------------------------------------------------- checks

def triple_key(a, b, c):
    return (key(a), key(b), key(c))

def check_counits():
    bad = 0
    for P in POSETS:
        full = frozenset(range(P[0]))
        # (eps_delta x id) delta = id : terms with P/~ an antichain
        left = Counter(key(inside(P, b)) for b, Q in adm(P) if not Q[1])
        # (id x eps_delta) delta = id : terms with P|~ an antichain
        right = Counter(key(Q) for b, Q in adm(P) if not inside(P, b)[1])
        if left != Counter([key(P)]) or right != Counter([key(P)]):
            bad += 1
    return bad

def check_coassoc():
    bad = []
    for P in POSETS:
        L = Counter()
        for b1, Q in adm(P):
            E = inside(P, b1)
            for b2, QQ in adm(Q):
                L[triple_key(QQ, inside(Q, b2), E)] += 1
        R = Counter()
        for b1, Q in adm(P):
            E = inside(P, b1)
            for b2, EQ in adm(E):
                R[triple_key(Q, EQ, inside(E, b2))] += 1
        if L != R:
            bad.append(key(P))
    return bad

def cointeraction(P, kind):
    full = frozenset(range(P[0]))
    L = Counter()
    for b, Q in adm(P, kind):
        for Dq in configs(Q):
            L[triple_key(restrict(Q, Dq), restrict(Q, frozenset(range(Q[0])) - Dq), inside(P, b))] += 1
    R = Counter()
    for D in configs(P):
        Pd, Pc = restrict(P, D), restrict(P, full - D)
        for b1, Q1 in adm(Pd, kind):
            for b2, Q2 in adm(Pc, kind):
                R[triple_key(Q1, Q2, dunion(inside(Pd, b1), inside(Pc, b2)))] += 1
    return L, R

def check_cointeraction(kind):
    bad = []
    for P in POSETS:
        L, R = cointeraction(P, kind)
        if L != R:
            bad.append((key(P), sum(L.values()), sum(R.values())))
    return bad

def check_antipode():
    bad = []
    for P in POSETS:
        if dict(antipode_rec(key(P))) != dict(antipode_formula(P)):
            bad.append(key(P))
    return bad

def check_action_endomorphism(maxn):
    f, g, lam = generic_char("f"), generic_char("g"), generic_char("l")
    lhs = act(conv(f, g), lam)
    rhs = conv(act(f, lam), act(g, lam))
    return [key(P) for P in POSETS if P[0] <= maxn and lhs(P) != rhs(P)]

def check_monoid_action(maxn):
    f, l1, l2 = generic_char("f"), generic_char("l"), generic_char("m")
    star = lambda a, b: act(a, b)   # (a x b) delta is the same formula
    lhs = act(f, star(l1, l2))
    rhs = act(act(f, l1), l2)
    return [key(P) for P in POSETS if P[0] <= maxn and lhs(P) != rhs(P)]

def check_inverse_of_grouping_count():
    """(zeta |> lam) * lam^- = eps, lam^-(P) = prod over components K of (-lam(K))"""
    lam = generic_char("l")
    zeta = lambda P: dict(ONE)
    Z = act(zeta, lam)
    def lam_minus(P):
        m = lam(P)
        s = (-1) ** len(components(P))
        return {k: s * v for k, v in m.items()}
    h = conv(Z, lam_minus)
    h2 = conv(lam_minus, Z)
    bad = []
    for P in POSETS:
        want = dict(ONE) if P[0] == 0 else {}
        if h(P) != want or h2(P) != want:
            bad.append(key(P))
    return bad

def check_sp_closure():
    bad = []
    for P in POSETS:
        if not n_free(P):
            continue
        for b, Q in adm(P):
            if not n_free(Q):
                bad.append((key(P), b, key(Q)))
    return bad

def is_cell(Q, status):
    """status: class -> 'd','a','p'; cell = below a started (d or a) position everything is done"""
    n, rel = Q
    for (i, j) in rel:
        if status[j] in "da" and status[i] != "d":
            return False
    return True

def check_straddle_cells(kind):
    """for D in Config P and ~ admissible: classify classes done/straddled/pending; is it a cell of P/~?"""
    for P in sorted(POSETS, key=lambda P: P[0]):
        for b, Q in adm(P, kind):
            for D in configs(P):
                st = []
                for blk in b:
                    k = sum(1 for x in blk if x in D)
                    st.append("d" if k == len(blk) else "p" if k == 0 else "a")
                if not is_cell(Q, st):
                    return (key(P), b, sorted(D), st)
    return None

def check_seq_straddle(maxn):
    """delta of P;Q: at most one class meets both P and Q, and it is (up-set of P);(down-set of Q).
    Count law: #adm(P;Q) = #adm P #adm Q + sum_{D != P, D' != 0} #adm(P|D) #adm(Q|D'^c)."""
    bad = []
    for P in POSETS:
        for Q in POSETS:
            if P[0] == 0 or Q[0] == 0 or P[0] + Q[0] > maxn:
                continue
            S = seq(P, Q)
            n = P[0]
            for b, _ in adm(S):
                strad = [blk for blk in b if any(x < n for x in blk) and any(x >= n for x in blk)]
                if len(strad) > 1:
                    bad.append(("two straddlers", key(P), key(Q), b))
                for blk in strad:
                    U = {x for x in blk if x < n}
                    Dq = {x - n for x in blk if x >= n}
                    upP = all(j in U for (i, j) in P[1] if i in U)
                    dnQ = all(i in Dq for (i, j) in Q[1] if j in Dq)
                    if not (upP and dnQ):
                        bad.append(("straddler not U;D'", key(P), key(Q), b))
            fullP, fullQ = frozenset(range(P[0])), frozenset(range(Q[0]))
            rhs = len(adm(P)) * len(adm(Q)) + sum(
                len(adm(restrict(P, D))) * len(adm(restrict(Q, fullQ - D2)))
                for D in configs(P) if D != fullP for D2 in configs(Q) if D2)
            if rhs != len(adm(S)):
                bad.append(("count", key(P), key(Q), len(adm(S)), rhs))
    return bad

def lex_expand(P, blocks, Q):
    """(P/~)[P|K]: x < y iff [x] < [y] in P/~, or same class and x < y in P"""
    n, rel = P
    cl = {x: c for c, b in enumerate(blocks) for x in b}
    r = {(x, y) for x in range(n) for y in range(n)
         if (cl[x], cl[y]) in Q[1] or (cl[x] == cl[y] and (x, y) in rel)}
    return (n, frozenset(r))

def check_lex_refinement():
    """Config((P/~)[P|K]) subset of Config P; equal iff every class is a module"""
    bad = []
    for P in POSETS:
        cP = set(configs(P))
        for b, Q in adm(P):
            L = lex_expand(P, b, Q)
            assert P[1] <= L[1]
            cL = set(configs(L))
            mod = all(is_module(P, blk) for blk in b)
            if not cL <= cP or ((cL == cP) != mod):
                bad.append((key(P), b))
    return bad

def named_controls():
    out = {}
    C2 = (2, frozenset({(0, 1)}))
    K22 = (4, frozenset({(0, 2), (0, 3), (1, 2), (1, 3)}))
    N = (4, frozenset({(0, 2), (1, 2), (1, 3)}))
    A = dunion(dunion(C2, C2), C2)
    B = dunion(C2, K22)
    zeta = lambda P: dict(ONE)
    one = lambda P: dict(ONE)          # lam = 1 on every connected class
    Z = act(zeta, one)
    out["Z(C2)"] = Z(C2)
    out["Z(K22)"] = Z(K22)
    out["Z((a;a)||(a;a)||(a;a))"] = Z(A)
    out["Z((a;a)||((a||a);(a||a)))"] = Z(B)
    out["N admissible quotients"] = sorted(
        (tuple(map(tuple, b)), key(Q)) for b, Q in adm(N))
    out["S(N) formula"] = antipode_formula(N)
    # chains: delta(C_n) = sum over compositions
    for n in range(1, 6):
        Cn = (n, close(n, {(i, i + 1) for i in range(n - 1)}))
        out[f"#adm(C{n}) (compositions 2^(n-1))"] = len(adm(Cn))
        out[f"C{n} quotients all chains"] = all(len(Q[1]) == Q[0] * (Q[0] - 1) // 2 for b, Q in adm(Cn))
    # antichains: only the discrete partition
    for n in range(1, 6):
        An = (n, frozenset())
        out[f"#adm(A{n})"] = len(adm(An))
    return out

if __name__ == "__main__":
    print("posets <= 5:", Counter(P[0] for P in POSETS))
    print("counit failures:", check_counits())
    print("coassociativity failures:", check_coassoc())
    print("cointeraction (connected classes, acyclic quotient) failures:", check_cointeraction("conv"))
    cm = check_cointeraction("cmod")
    print("cointeraction (connected MODULES, acyclic quotient) failures:", len(cm), "first:", cm[:1])
    print("antipode formula failures:", check_antipode())
    print("action is a group endomorphism, generic chars, n<=4, failures:", check_action_endomorphism(4))
    print("right monoid action, generic chars, n<=4, failures:", check_monoid_action(4))
    print("(zeta|>lam)^{-1} = (-1)^comp lam, generic lam, failures:", check_inverse_of_grouping_count())
    sp = check_sp_closure()
    print("SP (N-free) closed under admissible quotient, failures:", len(sp), "first:", sp[:1])
    print("straddle classification is a cell (conv):", check_straddle_cells("conv"))
    print("straddle classification is a cell (cmod):", check_straddle_cells("cmod"))
    print("seq straddle law, |P|+|Q| <= 5, failures:", check_seq_straddle(5))
    print("Config(lex expansion) <= Config P, equality iff modules, failures:", check_lex_refinement())
    for k, v in named_controls().items():
        print(k, ":", v)
