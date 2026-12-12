"""S6 checks: graded dual of the poset (Config/Cell) bialgebra.

H = span of iso classes of finite posets; product = disjoint union (par);
Delta(P) = sum_{D in Config P} P|D (x) P|D^c.
Checks (unlabelled posets n <= 5, plus the controls):
  (1) dual product (collage product) structure constants: associativity,
      chain part = OGF (coefficient 1), antichain part = binomial (EGF).
  (2) zeta_{-a} o S = alpha_a  (alpha_a(Q) = a^|Q| [Q antichain]),
      S computed by Takeuchi's formula (uses the antipode).
  (3) Cell polynomial = (zeta_c * alpha_a * zeta_j)(P), with alpha_a from (2).
  (4) Reciprocity: Z(S(P)) = (-1)^|P| CoCell_P(j, a, c),
      CoCell = maps P -> {1<2<3}, levels 1 and 3 antichains, level 2 free.
  (5) Specialisations Z(c,-c,j) = j^n, Z(c,-j,j) = c^n.
Polynomials in (c, a, j) are dicts {(ec, ea, ej): int}.
"""
from itertools import permutations, combinations, product as iproduct
from collections import defaultdict

# ---------- polynomials ----------
def padd(p, q, s=1):
    r = defaultdict(int, p)
    for k, v in q.items():
        r[k] += s * v
    return {k: v for k, v in r.items() if v}

def pmul(p, q):
    r = defaultdict(int)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            r[(k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2])] += v1 * v2
    return {k: v for k, v in r.items() if v}

ONE = {(0, 0, 0): 1}
def mono(ec, ea, ej, coef=1):
    return {(ec, ea, ej): coef}

def subst(p, f):
    """f maps exponent triple -> polynomial of that monomial."""
    r = {}
    for k, v in p.items():
        r = padd(r, {kk: vv * v for kk, vv in f(k).items()})
    return r

# ---------- posets ----------
class Poset:
    def __init__(self, n, lt):
        self.n = n
        self.lt = frozenset(lt)  # set of (i, j) meaning i < j, transitively closed
    def less(self, i, j):
        return (i, j) in self.lt

def transitive(n, rel):
    for (a, b) in rel:
        for (c, d) in rel:
            if b == c and (a, d) not in rel:
                return False
    return True

def canon(n, lt):
    best = None
    for perm in permutations(range(n)):
        t = tuple(sorted((perm[a], perm[b]) for (a, b) in lt))
        if best is None or t < best:
            best = t
    return (n, best)

def all_posets(n):
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    seen = {}
    for k in range(len(pairs)+1):
        for rel in combinations(pairs, k):
            rel = set(rel)
            if transitive(n, rel):
                key = canon(n, rel)
                if key not in seen:
                    seen[key] = Poset(n, rel)
    return seen

def restrict(P, S):
    """induced subposet on the sorted list S of elements, relabelled 0..|S|-1"""
    idx = {x: i for i, x in enumerate(S)}
    return Poset(len(S), {(idx[a], idx[b]) for (a, b) in P.lt if a in idx and b in idx})

def downsets(P):
    res = []
    for m in range(1 << P.n):
        ok = True
        for (a, b) in P.lt:
            if (m >> b) & 1 and not (m >> a) & 1:
                ok = False; break
        if ok:
            res.append(m)
    return res

def elems(m, n):
    return [i for i in range(n) if (m >> i) & 1]

def is_antichain(P):
    return len(P.lt) == 0

# ---------- status-map polynomials ----------
def hom_poly(P, allowed, weight):
    """sum over f: P -> statuses with (f x, f y) in allowed for x<y, of prod weight[f x]"""
    tot = {}
    for f in iproduct(range(3), repeat=P.n):
        if all((f[a], f[b]) in allowed for (a, b) in P.lt):
            e = [0, 0, 0]
            for x in f:
                e[weight[x]] += 1
            tot = padd(tot, mono(*e))
    return tot

CELL_ALLOWED = {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)}   # d,a,p = 0,1,2
def cell_poly(P):
    return hom_poly(P, CELL_ALLOWED, {0: 0, 1: 1, 2: 2})   # d->c, a->a, p->j

COCELL_ALLOWED = {(0, 1), (0, 2), (1, 1), (1, 2)}          # levels 1,2,3 = 0,1,2 ; 1 and 3 strict
def cocell_poly(P):
    return hom_poly(P, COCELL_ALLOWED, {0: 2, 1: 1, 2: 0})  # level1 -> j, level2 -> a, level3 -> c

# ---------- antipode evaluated under a character (Takeuchi) ----------
def char_of_S(P, chi):
    """chi(S(P)) for chi multiplicative on par, via
    S(P) = sum_{chains 0=D0 < D1 < ... < Dk = P in J(P)} (-1)^k prod_i P|(Di \\ D(i-1))."""
    D = downsets(P)
    g = {0: ONE}
    for m in sorted(D, key=lambda x: bin(x).count('1')):
        if m == 0:
            continue
        acc = {}
        for m2 in D:
            if m2 != m and (m2 & ~m) == 0 and m2 in g:
                blk = restrict(P, elems(m & ~m2, P.n))
                acc = padd(acc, pmul(g[m2], chi(blk)))
        g[m] = {k: -v for k, v in acc.items()}
    return g[(1 << P.n) - 1]

def zeta_neg_a(Q):
    return mono(0, Q.n, 0, (-1) ** Q.n)

def alpha_a(Q):
    return mono(0, Q.n, 0) if is_antichain(Q) else {}

def cell_by_convolution(P):
    """(zeta_c * (zeta_{-a} o S) * zeta_j)(P) = sum_{D <= D'} c^|D| (zeta_{-a} S)(P|D'\\D) j^|P\\D'|"""
    D = downsets(P)
    tot = {}
    for d in D:
        for d2 in D:
            if d & ~d2 == 0:
                mid = restrict(P, elems(d2 & ~d, P.n))
                term = pmul(mono(bin(d).count('1'), 0, P.n - bin(d2).count('1')),
                            char_of_S(mid, zeta_neg_a))
                tot = padd(tot, term)
    return tot

# ---------- dual (collage) product structure constants ----------
def key_of(P):
    return canon(P.n, P.lt)

def coprod_keys(P):
    """multiset of (key D, key D^c) over D in Config P"""
    r = defaultdict(int)
    for d in downsets(P):
        r[(key_of(restrict(P, elems(d, P.n))), key_of(restrict(P, elems(((1 << P.n) - 1) & ~d, P.n))))] += 1
    return r

def run():
    pos = {}
    for n in range(0, 6):
        pos.update(all_posets(n))
    by_n = defaultdict(list)
    for k, P in pos.items():
        by_n[P.n].append(k)
    print("unlabelled posets per size:", [len(by_n[n]) for n in range(6)])

    # (1) structure constants c^R_{P,Q}
    C = {k: coprod_keys(P) for k, P in pos.items()}
    def prod_dual(x, y):  # x, y dicts key->coef ; returns dict key->coef
        r = defaultdict(int)
        for R, cop in C.items():
            for (p, q), m in cop.items():
                if p in x and q in y:
                    r[R] += m * x[p] * y[q]
        return {k: v for k, v in r.items() if v}
    assoc_ok, assoc_n = True, 0
    keys = list(pos)
    for p in keys:
        for q in keys:
            for s in keys:
                if pos[p].n + pos[q].n + pos[s].n <= 5 and min(pos[p].n, pos[q].n, pos[s].n) >= 1:
                    assoc_n += 1
                    l = prod_dual(prod_dual({p: 1}, {q: 1}), {s: 1})
                    r = prod_dual({p: 1}, prod_dual({q: 1}, {s: 1}))
                    if l != r:
                        assoc_ok = False
    print("(1) collage product associative on", assoc_n, "triples:", assoc_ok)
    chain = lambda n: canon(n, {(i, j) for i in range(n) for j in range(i+1, n)})
    anti = lambda n: canon(n, set())
    ok_c = all(prod_dual({chain(k): 1}, {chain(l): 1}).get(chain(k+l), 0) == 1
               for k in range(1, 5) for l in range(1, 6-k))
    from math import comb
    ok_a = all(prod_dual({anti(k): 1}, {anti(l): 1}).get(anti(k+l), 0) == comb(k+l, k)
               for k in range(1, 5) for l in range(1, 6-k))
    print("(1) chain coefficient 1 (OGF):", ok_c, "; antichain coefficient binomial (EGF):", ok_a)
    # example product: point * point
    pt = anti(1)
    print("    pt* . pt* =", prod_dual({pt: 1}, {pt: 1}))

    # (2)-(5)
    ok2 = ok3 = ok4 = ok5 = True
    for k, P in pos.items():
        if char_of_S(P, zeta_neg_a) != alpha_a(P):
            ok2 = False; print("(2) fails", k)
        Z = cell_poly(P)
        if cell_by_convolution(P) != Z:
            ok3 = False; print("(3) fails", k)
        lhs = char_of_S(P, cell_poly)
        rhs = {kk: v * (-1) ** P.n for kk, v in cocell_poly(P).items()}
        if lhs != rhs:
            ok4 = False; print("(4) fails", k, lhs, rhs)
        s1 = subst(Z, lambda e: mono(e[0] + e[1], 0, e[2], (-1) ** e[1]))
        s2 = subst(Z, lambda e: mono(e[0], 0, e[1] + e[2], (-1) ** e[1]))
        if s1 != mono(0, 0, P.n) or s2 != mono(P.n, 0, 0):
            ok5 = False; print("(5) fails", k)
    print("(2) zeta_{-a} o S = alpha_a on all", len(pos), "posets n<=5:", ok2)
    print("(3) Cell = zeta_c * alpha_a * zeta_j on all posets n<=5:", ok3)
    print("(4) Z o S = (-1)^n CoCell(j,a,c) on all posets n<=5:", ok4)
    print("(5) Z(c,-c,j)=j^n and Z(c,-j,j)=c^n on all posets n<=5:", ok5)

    # controls
    def show(name, P):
        Z = cell_poly(P)
        print(f"  {name}: #Config={sum(v for k,v in Z.items() if k[1]==0)}"
              f" #Cell={sum(Z.values())}  Z(1,-1,1)={sum(v*(-1)**k[1] for k,v in Z.items())}"
              f"  (3) {cell_by_convolution(P)==Z}  (4) {char_of_S(P, cell_poly)=={kk: v*(-1)**P.n for kk,v in cocell_poly(P).items()}}")
    print("controls:")
    show("C-lin chain5", Poset(5, {(i, j) for i in range(5) for j in range(i+1, 5)}))
    show("C-anti antichain5", Poset(5, set()))
    show("C-N  (a<c, b<c, b<d)", Poset(4, {(0, 2), (1, 2), (1, 3)}))
    show("C-root tree rule(I||I) (2 leaves < root)", Poset(3, {(0, 2), (1, 2)}))
    show("C-root opposite (root < 2 leaves)", Poset(3, {(0, 1), (0, 2)}))
    P1 = Poset(6, {(0, 1), (2, 3), (4, 5)})
    P2 = Poset(6, {(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)})
    show("C-auto P1=(a;a)||(a;a)||(a;a)", P1)
    show("C-auto P2=(a;a)||((a||a);(a||a))", P2)
    Z1, Z2 = cell_poly(P1), cell_poly(P2)
    print("  C-auto: cell polynomials differ:", Z1 != Z2)

if __name__ == "__main__":
    run()
