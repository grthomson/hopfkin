"""S8 check script: primitives of the checkpoint coalgebra and linear concurrency semantics.

H_L = Q-span of isomorphism classes of finite L-labelled posets.
  ;  ordinal sum (P below Q)        -- associative, unit = empty poset
  || disjoint union                -- commutative
  Delta(P) = sum_{D downset} P|D (x) P|D^c   (checkpoint coproduct, with multiplicity)

Checks (n = number of events):
 (A) ui-law  Delta(P;Q) = Delta(P)(1(x)Q) + (P(x)1)Delta(Q) - P(x)Q
 (B) e := sum_k (-1)^{k-1} mu^{k-1} Dbar^{k-1}  (mu = ;) satisfies
       Dbar e(P) = 0,  e(P;Q) = 0 (P,Q nonempty),  P = sum_k e^{*k}(P)
     dim Prim_n = #(;-irreducible classes of size n)
 (C) semantics Phi in {Log, St2, St, SF}: Phi is a ;-morphism, a coalgebra morphism
     (and a ||-morphism into shuffle / quasi-shuffle), and
       ker Phi_n = < ker Phi cap Prim >_n   (biideal theorem), with dims of U_Phi,n
     chain U_SF <= U_St <= U_St2 <= U_Log = Prim_{>=2}
 (D) controls: C-auto pair, N, expansion law, refutations.
Run: python -I spectrum.py
"""
import itertools
import sys
from fractions import Fraction
from collections import defaultdict
from functools import lru_cache

# ---------------------------------------------------------------- posets
# a poset key: (labels tuple, rels tuple of (i,j) meaning i<j), canonical


def tclose(n, rel):
    r = set(rel)
    ch = True
    while ch:
        ch = False
        for (a, b) in list(r):
            for (c, d) in list(r):
                if b == c and (a, d) not in r:
                    r.add((a, d)); ch = True
    return r


@lru_cache(maxsize=None)
def canon(labels, rels):
    n = len(labels)
    best = None
    for p in itertools.permutations(range(n)):
        lab = [None] * n
        for i in range(n):
            lab[p[i]] = labels[i]
        key = (tuple(lab), tuple(sorted((p[a], p[b]) for (a, b) in rels)))
        if best is None or key < best:
            best = key
    return best


def mk(labels, rels):
    return canon(tuple(labels), tuple(sorted(tclose(len(labels), rels))))


EMPTY = ((), ())


def size(P):
    return len(P[0])


def restrict(P, sub):
    sub = sorted(sub)
    idx = {v: i for i, v in enumerate(sub)}
    lab = [P[0][v] for v in sub]
    rel = [(idx[a], idx[b]) for (a, b) in P[1] if a in idx and b in idx]
    return canon(tuple(lab), tuple(sorted(rel)))


def par(P, Q):
    n = size(P)
    return canon(P[0] + Q[0], tuple(sorted(list(P[1]) + [(a + n, b + n) for (a, b) in Q[1]])))


def seq(P, Q):
    n, m = size(P), size(Q)
    rel = list(P[1]) + [(a + n, b + n) for (a, b) in Q[1]] + [(i, n + j) for i in range(n) for j in range(m)]
    return canon(P[0] + Q[0], tuple(sorted(rel)))


@lru_cache(maxsize=None)
def downsets(P):
    n = size(P)
    below = [set(a for (a, b) in P[1] if b == v) for v in range(n)]
    out = []
    for mask in range(1 << n):
        s = {v for v in range(n) if mask >> v & 1}
        if all(below[v] <= s for v in s):
            out.append(frozenset(s))
    return out


def all_posets(n, L):
    """all canonical L-labelled posets of size n"""
    orders = [set()]
    for k in range(1, n + 1):
        new = []
        for rel in orders:
            old = range(k - 1)
            below = {v: {a for (a, b) in rel if b == v} for v in old}
            above = {v: {b for (a, b) in rel if a == v} for v in old}
            subsets = [frozenset(s) for r in range(k) for s in itertools.combinations(old, r)]
            downs = [s for s in subsets if all(below[v] <= s for v in s)]
            ups = [s for s in subsets if all(above[v] <= s for v in s)]
            for D in downs:
                for U in ups:
                    if D & U:
                        continue
                    if any((d, u) not in rel for d in D for u in U):
                        continue
                    r2 = set(rel) | {(d, k - 1) for d in D} | {(k - 1, u) for u in U}
                    new.append(r2)
        orders = new
    res = set()
    for rel in orders:
        for lab in itertools.product(L, repeat=n):
            res.add(canon(tuple(lab), tuple(sorted(rel))))
    return sorted(res)


# ---------------------------------------------------------------- linear algebra over Q
def vadd(u, v, c=1):
    w = dict(u)
    for k, x in v.items():
        w[k] = w.get(k, 0) + c * x
        if w[k] == 0:
            del w[k]
    return w


def rank(vectors):
    """rank of a list of dict-vectors"""
    rows = [dict(v) for v in vectors if v]
    r = 0
    pivots = []
    basis = []
    for v in rows:
        v = {k: Fraction(x) for k, x in v.items()}
        for (pk, bv) in basis:
            if pk in v:
                v = vadd(v, bv, -v[pk] / bv[pk])
        if v:
            pk = min(v)
            basis.append((pk, v))
            r += 1
    return r


def nullspace(basis_keys, image):
    """basis_keys: list; image: key -> dict. returns basis (dicts over basis_keys) of the kernel"""
    cols = list(basis_keys)
    # Gaussian elimination on augmented rows [image | identity]
    rows = []
    for k in cols:
        rows.append(({kk: Fraction(x) for kk, x in image(k).items()}, {k: Fraction(1)}))
    basis = []
    kernel = []
    for (img, tag) in rows:
        for (pk, bimg, btag) in basis:
            if pk in img:
                c = img[pk] / bimg[pk]
                img = vadd(img, bimg, -c)
                tag = vadd(tag, btag, -c)
        if img:
            basis.append((min(img), img, tag))
        else:
            kernel.append(tag)
    return kernel


def lin(f, v):
    """extend f: key -> dict linearly to dict v"""
    out = {}
    for k, c in v.items():
        out = vadd(out, f(k), c)
    return out


# ---------------------------------------------------------------- H structure
@lru_cache(maxsize=None)
def delta(P):
    out = defaultdict(int)
    n = size(P)
    for D in downsets(P):
        out[(restrict(P, D), restrict(P, set(range(n)) - D))] += 1
    return dict(out)


def dbar(P):
    return {k: c for k, c in delta(P).items() if k[0] != EMPTY and k[1] != EMPTY}


def lin2(f, t):
    """t: dict over pairs; f(a,b)->dict"""
    out = {}
    for (a, b), c in t.items():
        out = vadd(out, f(a, b), c)
    return out


def seqv(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = vadd(out, {seq(a, b): 1}, x * y)
    return out


@lru_cache(maxsize=None)
def e_(P):
    """e(P) = P - sum e(P1);P2 over Dbar(P)"""
    if P == EMPTY:
        return ()
    out = {P: 1}
    for (a, b), c in dbar(P).items():
        out = vadd(out, seqv(dict(e_(a)), {b: 1}), -c)
    return tuple(sorted(out.items()))


def e(P):
    return dict(e_(P))


def dbar_vec(v):
    out = {}
    for P, c in v.items():
        out = vadd(out, dbar(P), c)
    return out


def e_star_sum(P):
    """sum_k e^{*k}(P) via iterated reduced coproduct, mu = ;"""
    total = {}
    # terms: list of (tuple of posets, coeff)
    level = {(P,): 1}
    while level:
        for parts, c in level.items():
            prod = {EMPTY: 1}
            for q in parts:
                prod = seqv(prod, e(q))
            total = vadd(total, prod, c)
        nxt = defaultdict(int)
        for parts, c in level.items():
            for i, q in enumerate(parts):
                pass
            # split the last part only (coassociativity: iterate on last factor)
            q = parts[-1]
            for (a, b), d in dbar(q).items():
                nxt[parts[:-1] + (a, b)] += c * d
        level = {k: v for k, v in nxt.items() if v}
    return total


def seq_irreducible(P):
    n = size(P)
    if n == 0:
        return False
    for D in downsets(P):
        if 0 < len(D) < n:
            Dc = set(range(n)) - D
            rels = set(P[1])
            if all((a, b) in rels for a in D for b in Dc):
                return False
    return True


# ---------------------------------------------------------------- semantics
def minimal(P, rem):
    return [v for v in rem if not any(a in rem for (a, b) in P[1] if b == v)]


@lru_cache(maxsize=None)
def Log(P):
    """multiset of label words of linear extensions"""
    n = size(P)
    @lru_cache(maxsize=None)
    def go(done):
        rem = frozenset(range(n)) - done
        if not rem:
            return {(): 1}
        out = defaultdict(int)
        for v in minimal(P, rem):
            for w, c in go(done | {v}).items():
                out[(P[0][v],) + w] += c
        return dict(out)
    return tuple(sorted(go(frozenset()).items()))


def make_St(k):
    @lru_cache(maxsize=None)
    def St(P):
        n = size(P)
        @lru_cache(maxsize=None)
        def go(done):
            rem = frozenset(range(n)) - done
            if not rem:
                return {(): 1}
            out = defaultdict(int)
            mins = minimal(P, rem)
            for r in range(1, min(k, len(mins)) + 1):
                for S in itertools.combinations(mins, r):
                    letter = tuple(sorted(P[0][v] for v in S))
                    for w, c in go(done | frozenset(S)).items():
                        out[(letter,) + w] += c
            return dict(out)
        return tuple(sorted(go(frozenset()).items()))
    return St


St = make_St(99)
St2 = make_St(2)


@lru_cache(maxsize=None)
def SF(P):
    """start/finish (split) logs: words over ('s',l),('f',l)"""
    n = size(P)
    below = [set(a for (a, b) in P[1] if b == v) for v in range(n)]
    @lru_cache(maxsize=None)
    def go(started, done):
        if len(done) == n:
            return {(): 1}
        out = defaultdict(int)
        for v in range(n):
            if v not in started and below[v] <= done:
                for w, c in go(started | {v}, done).items():
                    out[(('s', P[0][v]),) + w] += c
            if v in started and v not in done:
                for w, c in go(started, done | {v}).items():
                    out[(('f', P[0][v]),) + w] += c
        return dict(out)
    return tuple(sorted(go(frozenset(), frozenset()).items()))


def balanced(w):
    return sum(1 if x[0] == 's' else -1 for x in w) == 0


def deconcat(v, ok=lambda w: True):
    out = {}
    for w, c in v.items():
        for i in range(len(w) + 1):
            if ok(w[:i]):
                out = vadd(out, {(w[:i], w[i:]): 1}, c)
    return out


def concat(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = vadd(out, {a + b: 1}, x * y)
    return out


@lru_cache(maxsize=None)
def shuffle_w(a, b):
    if not a:
        return ((b, 1),)
    if not b:
        return ((a, 1),)
    out = defaultdict(int)
    for w, c in shuffle_w(a[1:], b):
        out[(a[0],) + w] += c
    for w, c in shuffle_w(a, b[1:]):
        out[(b[0],) + w] += c
    return tuple(out.items())


@lru_cache(maxsize=None)
def qshuffle_w(a, b, k=99):
    if not a:
        return ((b, 1),)
    if not b:
        return ((a, 1),)
    out = defaultdict(int)
    for w, c in qshuffle_w(a[1:], b, k):
        out[(a[0],) + w] += c
    for w, c in qshuffle_w(a, b[1:], k):
        out[(b[0],) + w] += c
    m = tuple(sorted(a[0] + b[0]))
    if len(m) <= k:
        for w, c in qshuffle_w(a[1:], b[1:], k):
            out[(m,) + w] += c
    return tuple(out.items())


def prodv(u, v, f):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = vadd(out, dict(f(a, b)), x * y)
    return out


# ---------------------------------------------------------------- main
def run(L, NMAX, report):
    print(f"=== labels {L}, n <= {NMAX} ===")
    basis = {n: all_posets(n, L) for n in range(0, NMAX + 1)}
    print("classes per n:", [len(basis[n]) for n in basis])
    allP = [P for n in basis for P in basis[n]]
    sems = {
        'Log': (lambda P: dict(Log(P)), deconcat, shuffle_w),
        'St2': (lambda P: dict(St2(P)), deconcat, lambda a, b: qshuffle_w(a, b, 2)),
        'St': (lambda P: dict(St(P)), deconcat, lambda a, b: qshuffle_w(a, b, 99)),
        'SF': (lambda P: dict(SF(P)), lambda v: deconcat(v, balanced), shuffle_w),
    }
    # (A) ui-law
    bad = 0
    for P in allP:
        for Q in allP:
            if size(P) + size(Q) > NMAX:
                continue
            lhs = delta(seq(P, Q))
            rhs = {}
            for (a, b), c in delta(P).items():
                rhs = vadd(rhs, {(a, seq(b, Q)): 1}, c)
            for (a, b), c in delta(Q).items():
                rhs = vadd(rhs, {(seq(P, a), b): 1}, c)
            rhs = vadd(rhs, {(P, Q): 1}, -1)
            if lhs != rhs:
                bad += 1
    print("(A) ui-law failures:", bad)
    # (B) e properties
    bad_prim = bad_prod = bad_recon = 0
    for P in allP:
        if P == EMPTY:
            continue
        if dbar_vec(e(P)):
            bad_prim += 1
        if e_star_sum(P) != {P: 1}:
            bad_recon += 1
    for P in allP:
        for Q in allP:
            if P != EMPTY and Q != EMPTY and size(P) + size(Q) <= NMAX:
                if e(seq(P, Q)):
                    bad_prod += 1
    print("(B) Dbar e != 0:", bad_prim, "| e(P;Q) != 0:", bad_prod, "| sum e^{*k} != id:", bad_recon)
    prim = {}
    for n in range(1, NMAX + 1):
        prim[n] = nullspace(basis[n], dbar)
        irr = sum(1 for P in basis[n] if seq_irreducible(P))
        rk_e = rank([e(P) for P in basis[n] if seq_irreducible(P)])
        print(f"    n={n}: dim Prim={len(prim[n])}, #;-irreducible={irr}, rank e(irreducibles)={rk_e}")
    # (C) semantics
    U = {}
    for name, (phi, dT, mulT) in sems.items():
        bad_seq = bad_co = bad_par = 0
        for P in allP:
            co_l = dT(phi(P))
            co_r = {}
            for (a, b), c in delta(P).items():
                for w1, x in phi(a).items():
                    for w2, y in phi(b).items():
                        co_r = vadd(co_r, {(w1, w2): 1}, c * x * y)
            if co_l != co_r:
                bad_co += 1
            for Q in allP:
                if size(P) + size(Q) > NMAX:
                    continue
                if phi(seq(P, Q)) != concat(phi(P), phi(Q)):
                    bad_seq += 1
                if phi(par(P, Q)) != prodv(phi(P), phi(Q), mulT):
                    bad_par += 1
        print(f"(C) {name}: ;-morphism failures {bad_seq}, coalgebra failures {bad_co}, ||-morphism failures {bad_par}")
        U[name] = {}
        for n in range(1, NMAX + 1):
            ker = nullspace(basis[n], phi)
            # U_n = ker Phi cap Prim_n
            pb = prim[n]
            comb = nullspace(list(range(len(pb))), lambda i: lin(phi, pb[i]))
            Un = [lin(lambda i: pb[i], c) for c in comb]
            U[name][n] = Un
            # <U>_n = span x;u;y with deg x + deg u + deg y = n
            gens = []
            for j in range(1, n + 1):
                for u in U[name].get(j, []):
                    for i in range(0, n - j + 1):
                        k = n - j - i
                        for x in basis[i]:
                            for y in basis[k]:
                                gens.append(seqv(seqv({x: 1}, u), {y: 1}))
            rk_ideal = rank(gens)
            rk_both = rank(gens + ker)
            print(f"    n={n}: dim ker={len(ker)}, dim U_n={len(Un)}, dim <U>_n={rk_ideal}, dim(<U>+ker)={rk_both}"
                  + ("  OK" if rk_ideal == len(ker) == rk_both else "  MISMATCH"))
    # chain of U's
    order = ['SF', 'St', 'St2', 'Log']
    for n in range(1, NMAX + 1):
        msg = []
        for a, b in zip(order, order[1:]):
            ra = rank(U[a][n]); rab = rank(U[a][n] + U[b][n])
            msg.append(f"U_{a} <= U_{b}: {rab == rank(U[b][n])}")
        print(f"    n={n} chain: " + ", ".join(msg) + "  dims " + str([len(U[x][n]) for x in order])
              + f"  dim Prim={len(prim[n])}")
    return basis, prim, U


def show(v, fmt=None):
    def f(P):
        return str(P[0]) + str(list(P[1]))
    return " ".join(f"{'+' if c > 0 else '-'}{abs(c)}*{f(P)}" for P, c in sorted(v.items(), key=lambda t: (size(t[0]), t[0])))


if __name__ == '__main__':
    run(('a',), 5, True)
    run(('a', 'b'), 3, True)

    print("=== controls ===")
    a = mk(['a'], []); b = mk(['b'], [])
    # expansion law
    print("e(a||b) =", show(e(par(a, b))))
    print("Log(e(a||b)) =", lin(lambda P: dict(Log(P)), e(par(a, b))))
    # N poset: x0<x2, x1<x2, x1<x3
    N = mk(['a'] * 4, [(0, 2), (1, 2), (1, 3)])
    eN = e(N)
    print("N ;-irreducible:", seq_irreducible(N), "| #terms e(N):", len(eN), "| sum of coeffs:", sum(eN.values()))
    print("e(N) =", show(eN))
    for nm, phi in [('Log', Log), ('St', St), ('SF', SF)]:
        print(f"  {nm}(e(N)) =", lin(lambda P: dict(phi(P)), eN))
    # C-auto pair (6 events, one label)
    pt = mk(['a'], []); C2 = seq(pt, pt); A2 = par(pt, pt)
    P1 = par(par(C2, C2), C2)
    P2 = par(C2, seq(A2, A2))
    for nm, phi in [('Log', Log), ('St', St), ('SF', SF)]:
        v1, v2 = dict(phi(P1)), dict(phi(P2))
        print(f"C-auto {nm}: equal multisets {v1 == v2}; equal supports {set(v1) == set(v2)};"
              f" total {sum(v1.values())} vs {sum(v2.values())}")
    # refutation: (||,;)-ideal generated by Prim_2 in degree 3 vs ker Log_3 (one label)
    g = e(A2)
    deg3 = [seqv({pt: 1}, g), seqv(g, {pt: 1}), lin(lambda P: {par(P, pt): 1}, g)]
    b3 = all_posets(3, ('a',))
    kerLog3 = nullspace(b3, lambda P: dict(Log(P)))
    print("(||,;)-ideal of Prim_2 in degree 3: rank", rank(deg3), "vs dim ker Log_3", len(kerLog3))
    # 2+2 and SF
    TT = par(C2, C2)
    b4 = all_posets(4, ('a',))
    kerSF4 = nullspace(b4, lambda P: dict(SF(P)))
    print("dim ker SF_4 =", len(kerSF4), "; a kernel vector:", show(kerSF4[0]) if kerSF4 else None)
    # antipode remark: Log(S P) = (-1)^n Log(P^op)
