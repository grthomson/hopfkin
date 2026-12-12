"""S5 scratch: antipode of the poset Hopf algebra (labelled; product = disjoint union,
coproduct = restriction to downset (x) restriction to complement).

Checks (exhaustive, all labelled strict orders on n <= NMAX elements):
 (a) Takeuchi/recursive antipode  ==  transaction formula
        S(P) = sum_{pi in Atom(P)} (-1)^{|pi|} P|pi
     Atom(P) = set partitions into blocks K with P|K connected and quotient P/pi acyclic;
     P|pi = P with every relation between different blocks erased.
 (b) support of S(P): every poset q in it is a weakening of P (q subset of P as relations);
     no relation is ever reversed.
 (c) zeta o S = Moebius: sum of coefficients = (-1)^n [P antichain].
 (d) op o S = S o op.
 (e) QSym: sum_pi (-1)^{|pi|} Gamma_weak(P|pi) = (-1)^n Gamma_strict(P^op)   (ABS + Stanley)
     and record how often Gamma_strict(P^op) != Gamma_strict(P) (op genuinely needed).
 (f) C-anti / C-lin: on forests (roots maximal) |Atom| = 2^{#Hasse edges}; on chains 2^{n-1}.
Run: python -I antipode.py
"""
import itertools
import sys
from functools import lru_cache

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5


def closure(n, rel):
    r = set(rel)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(r):
            for (c, d) in list(r):
                if b == c and (a, d) not in r:
                    r.add((a, d)); changed = True
    return r


def all_posets(n):
    """all strict partial orders on range(n), by adding element n-1 to orders on n-1."""
    if n == 0:
        return [frozenset()]
    out = []
    new = n - 1
    for r in all_posets(n - 1):
        els = range(n - 1)
        down_sets = [set(s) for k in range(n) for s in itertools.combinations(els, k)
                     if all((x in s) for y in s for x in els if (x, y) in r)]
        up_sets = [set(s) for k in range(n) for s in itertools.combinations(els, k)
                   if all((y in s) for x in s for y in els if (x, y) in r)]
        for D in down_sets:
            for U in up_sets:
                if D & U:
                    continue
                if all((d, u) in r for d in D for u in U):
                    out.append(frozenset(r | {(d, new) for d in D} | {(new, u) for u in U}))
    return out


# An element of H: dict  (ground frozenset, rel frozenset) -> int
def restrict(rel, S):
    return frozenset((a, b) for (a, b) in rel if a in S and b in S)


def downsets(ground, rel):
    g = sorted(ground)
    for k in range(len(g) + 1):
        for s in itertools.combinations(g, k):
            s = set(s)
            if all(a in s for (a, b) in rel if b in s):
                yield frozenset(s)


def add(acc, key, c):
    v = acc.get(key, 0) + c
    if v:
        acc[key] = v
    elif key in acc:
        del acc[key]


def mul(x, y):
    out = {}
    for (g1, r1), c1 in x.items():
        for (g2, r2), c2 in y.items():
            assert not (g1 & g2)
            add(out, (g1 | g2, r1 | r2), c1 * c2)
    return out


@lru_cache(maxsize=None)
def antipode(ground, rel):
    """S(P) = - sum_{D downset, D != P} S(P|D) * P|D^c  (from m(S (x) id)Delta = 0)."""
    if not ground:
        return ((frozenset(), frozenset()), 1),
    out = {}
    for D in downsets(ground, rel):
        if D == ground:
            continue
        sd = dict(antipode(D, restrict(rel, D)))
        C = ground - D
        prod = mul(sd, {(C, restrict(rel, C)): 1})
        for k, c in prod.items():
            add(out, k, -c)
    return tuple(sorted(out.items(), key=repr))


def set_partitions(xs):
    xs = list(xs)
    if not xs:
        yield []
        return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def connected(K, rel):
    K = list(K)
    if len(K) <= 1:
        return True
    seen = {K[0]}
    stack = [K[0]]
    Ks = set(K)
    while stack:
        x = stack.pop()
        for y in Ks:
            if y not in seen and ((x, y) in rel or (y, x) in rel):
                seen.add(y); stack.append(y)
    return seen == Ks


def acyclic_quotient(blocks, rel):
    idx = {x: i for i, B in enumerate(blocks) for x in B}
    arcs = {(idx[a], idx[b]) for (a, b) in rel if idx[a] != idx[b]}
    m = len(blocks)
    indeg = [0] * m
    for (_, j) in arcs:
        indeg[j] += 1
    # Kahn on the arc set (with multiplicity removed)
    adj = {i: [j for (k, j) in arcs if k == i] for i in range(m)}
    q = [i for i in range(m) if indeg[i] == 0]
    seen = 0
    while q:
        i = q.pop(); seen += 1
        for j in adj[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                q.append(j)
    return seen == m


def atoms(ground, rel):
    for p in set_partitions(sorted(ground)):
        if all(connected(K, rel) for K in p) and acyclic_quotient(p, rel):
            yield p


def transaction_formula(ground, rel):
    out = {}
    for p in atoms(ground, rel):
        idx = {x: i for i, B in enumerate(p) for x in B}
        q = frozenset((a, b) for (a, b) in rel if idx[a] == idx[b])
        add(out, (ground, q), (-1) ** len(p))
    return out


# ---------- QSym (monomial basis: compositions as tuples) ----------
@lru_cache(maxsize=None)
def gamma_t(ground, rel, strict):
    """P-partition enumerator: sum over surjections f: P -> [k] with x<y => f x <= f y
    (weak) or f x < f y (strict), of M_{profile}."""
    g = sorted(ground)
    n = len(g)
    out = {}
    for k in range(1, n + 1) if n else [0]:
        for f in itertools.product(range(k), repeat=n):
            if set(f) != set(range(k)):
                continue
            fv = dict(zip(g, f))
            ok = all((fv[a] < fv[b]) if strict else (fv[a] <= fv[b]) for (a, b) in rel)
            if ok:
                prof = tuple(f.count(j) for j in range(k))
                add(out, prof, 1)
    if n == 0:
        out = {(): 1}
    return tuple(out.items())


def gamma(ground, rel, strict):
    return dict(gamma_t(ground, rel, strict))


def op(rel):
    return frozenset((b, a) for (a, b) in rel)


def main():
    tot = 0
    forests = [0, 0]
    for n in range(0, NMAX + 1):
        posets = all_posets(n)
        ground = frozenset(range(n))
        nA = nB = nC = nD = nE = nOpNeeded = 0
        chains_total = atoms_total = 0
        for rel in posets:
            S = dict(antipode(ground, rel))
            T = transaction_formula(ground, rel)
            nA += (S == T)
            # (b) weakening support
            nB += all(q <= rel for (_, q) in S)
            # (c) Moebius
            antichain = len(rel) == 0
            nC += (sum(S.values()) == ((-1) ** n if antichain else 0))
            # (d) op o S == S o op
            Sop = dict(antipode(ground, op(rel)))
            nD += ({(g, op(q)): c for (g, q), c in S.items()} == Sop)
            # (e) QSym
            if n <= 4 or NMAX <= 5:
                lhs = {}
                for (g, q), c in S.items():
                    for prof, d in gamma(g, q, strict=False).items():
                        add(lhs, prof, c * d)
                rhs = {k: ((-1) ** n) * v for k, v in gamma(ground, op(rel), strict=True).items()}
                nE += (lhs == rhs)
                nOpNeeded += (gamma(ground, op(rel), True) != gamma(ground, rel, True))
            na = sum(1 for _ in atoms(ground, rel))
            atoms_total += na
            # (f) forests with roots maximal: each element has <= 1 upper cover
            cov = {(a, b) for (a, b) in rel
                   if not any((a, c) in rel and (c, b) in rel for c in ground)}
            if all(sum(1 for (a, b) in cov if a == x) <= 1 for x in ground):
                forests[0] += 1
                forests[1] += (na == 2 ** len(cov))
        tot += len(posets)
        print(f"    forests(roots max) {forests[0]}, |Atom|=2^#edges on {forests[1]}")
        forests[0] = forests[1] = 0
        print(f"n={n}: posets={len(posets)}  (a) S==transaction {nA}  (b) weakening-only {nB}  "
              f"(c) zetaS=mu {nC}  (d) opS=Sop {nD}  (e) QSym undo identity {nE}  "
              f"[Gamma_strict(P^op)!=Gamma_strict(P): {nOpNeeded}]")

    # ---- controls ----
    print("\n-- controls --")
    def show(name, ground, rel):
        S = transaction_formula(ground, rel)
        print(name, "|Atom| =", sum(1 for _ in atoms(ground, rel)))
        for (g, q), c in sorted(S.items(), key=lambda kv: (len(kv[0][1]), sorted(kv[0][1]))):
            print("   ", "%+d" % c, sorted(q))
    # chain 0<1<2<3
    ch = frozenset(closure(4, {(0, 1), (1, 2), (2, 3)}))
    show("C-lin chain4", frozenset(range(4)), ch)
    # antichain
    show("C-anti antichain3", frozenset(range(3)), frozenset())
    # forest, roots maximal: 0,1 < 2 ; 3 < 4 ; tree 0,1<2<... use 0<2,1<2,2<4,3<4
    fo = frozenset(closure(5, {(0, 2), (1, 2), (2, 4), (3, 4)}))
    hasse = 4
    n_at = sum(1 for _ in atoms(frozenset(range(5)), fo))
    print("C-anti tree (0,1<2; 2,3<4) |Atom| =", n_at, " 2^#edges =", 2 ** hasse,
          " S==CK all-edge-cut formula:", n_at == 2 ** hasse)
    # N poset a<c, b<c, b<d  as 0<2,1<2,1<3
    N = frozenset({(0, 2), (1, 2), (1, 3)})
    show("C-N  N(0<2,1<2,1<3)", frozenset(range(4)), N)
    # Lambda vs V in QSym: op needed
    L = frozenset({(0, 2), (1, 2)})
    print("Lambda: Gamma_strict(P) =", gamma(frozenset(range(3)), L, True),
          " Gamma_strict(P^op) =", gamma(frozenset(range(3)), op(L), True))


if __name__ == "__main__":
    main()
