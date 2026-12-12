"""Shared hunt toolkit: finite labelled posets and the P17 checkpoint bialgebra, exact over Q.

Built from research/hunt/lines/S8/spectrum.py (core, coproduct, linear algebra) and
research/hunt/lines/S2/observe.py (class predicates, linear extensions). Use this instead of
writing a new per-agent toolkit. Import with:

    import sys; sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
    import posets as ps

Representation: a poset is a canonical key (labels: tuple, rels: tuple of (i, j) meaning i < j),
transitively closed, canonical up to label-preserving isomorphism. Unlabelled = one label, e.g. 'a'.
Vectors are dicts key -> coefficient (int or Fraction); tensors are dicts over (key, key) pairs.

  par(P,Q)  parallel composition (disjoint union, the algebra product)
  seq(P,Q)  sequential composition (ordinal sum, P below Q)
  delta(P)  checkpoint coproduct  sum_{D downset} P|D (x) P|D^c  (with multiplicity)
  antipode(P)  Takeuchi recursion for (par, delta)

Sizes: keep to the controls plus n <= 5 (brief). Canonical forms are brute force.
"""
import itertools
from fractions import Fraction
from collections import defaultdict
from functools import lru_cache

# ---------------------------------------------------------------- posets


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


def mk(labels, rels=()):
    """build a canonical poset from labels (str or sequence) and generating relations"""
    labels = tuple(labels)
    return canon(labels, tuple(sorted(tclose(len(labels), rels))))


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


def op(P):
    return canon(P[0], tuple(sorted((b, a) for (a, b) in P[1])))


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


def all_posets(n, L="a"):
    """all canonical L-labelled posets of size n (unlabelled: L='a'; counts 1,1,2,5,16,63)"""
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


# ---------------------------------------------------------------- classes (induced patterns)


def _has_induced(P, pat_n, pat):
    n = size(P)
    s = set(P[1])
    pats = set(pat)
    for sub in itertools.permutations(range(n), pat_n):
        if all(((sub[i], sub[j]) in s) == ((i, j) in pats)
               for i in range(pat_n) for j in range(pat_n) if i != j):
            return True
    return False


N_PAT = [(0, 2), (1, 2), (1, 3)]  # a<c, b<c, b<d
TWO_TWO = [(0, 1), (2, 3)]


def is_sp(P):
    """series-parallel = N-free"""
    return size(P) < 4 or not _has_induced(P, 4, N_PAT)


def is_interval(P):
    """interval order = (2+2)-free (Fishburn)"""
    return size(P) < 4 or not _has_induced(P, 4, TWO_TWO)


def is_weak(P):
    """weak order = (1+2)-free"""
    return size(P) < 3 or not _has_induced(P, 3, [(0, 1)])


def is_chain(P):
    n = size(P)
    return len(P[1]) == n * (n - 1) // 2


def is_antichain(P):
    return len(P[1]) == 0


def is_forest_rootmax(P):
    """each element has at most one upper cover"""
    n = size(P)
    s = set(P[1])
    for x in range(n):
        ups = [y for y in range(n) if (x, y) in s]
        covers = [y for y in ups if not any((y2, y) in s for y2 in ups if y2 != y)]
        if len(covers) > 1:
            return False
    return True


def is_connected(P):
    n = size(P)
    if n == 0:
        return False
    adj = {i: set() for i in range(n)}
    for a, b in P[1]:
        adj[a].add(b); adj[b].add(a)
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u] - seen:
            seen.add(v); st.append(v)
    return len(seen) == n


def seq_irreducible(P):
    n = size(P)
    if n == 0:
        return False
    rels = set(P[1])
    for D in downsets(P):
        if 0 < len(D) < n:
            Dc = set(range(n)) - D
            if all((a, b) in rels for a in D for b in Dc):
                return False
    return True


def linear_extensions(P):
    """label words of linear extensions, as a multiset dict word -> count"""
    n = size(P)
    s = set(P[1])
    out = defaultdict(int)
    for perm in itertools.permutations(range(n)):
        pos = {v: i for i, v in enumerate(perm)}
        if all(pos[a] < pos[b] for (a, b) in s):
            out[tuple(P[0][v] for v in perm)] += 1
    return dict(out)


def ext(P, Q):
    """#{bijections phi: P -> Q, order-preserving} (same size; labels ignored)"""
    n = size(P)
    if size(Q) != n:
        return 0
    q = set(Q[1])
    return sum(1 for phi in itertools.permutations(range(n))
               if all((phi[a], phi[b]) in q for (a, b) in P[1]))


# ---------------------------------------------------------------- linear algebra over Q


def vadd(u, v, c=1):
    w = dict(u)
    for k, x in v.items():
        w[k] = w.get(k, 0) + c * x
        if w[k] == 0:
            del w[k]
    return w


def lin(f, v):
    """extend f: key -> dict linearly to dict v"""
    out = {}
    for k, c in v.items():
        out = vadd(out, f(k), c)
    return out


def lin2(f, t):
    """t: dict over pairs; f(a,b) -> dict"""
    out = {}
    for (a, b), c in t.items():
        out = vadd(out, f(a, b), c)
    return out


def rank(vectors):
    """rank of a list of dict-vectors"""
    basis = []
    r = 0
    for v in vectors:
        v = {k: Fraction(x) for k, x in v.items() if x}
        for (pk, bv) in basis:
            if pk in v:
                v = vadd(v, bv, -v[pk] / bv[pk])
        if v:
            basis.append((min(v), v))
            r += 1
    return r


def nullspace(basis_keys, image):
    """kernel of the linear map key -> image(key) (dict), as dicts over basis_keys"""
    basis = []
    kernel = []
    for k in basis_keys:
        img = {kk: Fraction(x) for kk, x in image(k).items() if x}
        tag = {k: Fraction(1)}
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


# ---------------------------------------------------------------- bialgebra structure


@lru_cache(maxsize=None)
def _delta(P):
    out = defaultdict(int)
    n = size(P)
    for D in downsets(P):
        out[(restrict(P, D), restrict(P, set(range(n)) - D))] += 1
    return tuple(sorted(out.items()))


def delta(P):
    """checkpoint coproduct: {(P|D, P|D^c): multiplicity}"""
    return dict(_delta(P))


def dbar(P):
    """reduced coproduct"""
    return {k: c for k, c in delta(P).items() if k[0] != EMPTY and k[1] != EMPTY}


def parv(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = vadd(out, {par(a, b): 1}, x * y)
    return out


def seqv(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = vadd(out, {seq(a, b): 1}, x * y)
    return out


@lru_cache(maxsize=None)
def _antipode(P):
    if P == EMPTY:
        return ((EMPTY, 1),)
    out = {P: -1}
    for (a, b), c in dbar(P).items():
        out = vadd(out, parv(dict(_antipode(a)), {b: 1}), -c)
    return tuple(sorted(out.items()))


def antipode(P):
    """Takeuchi: S(P) = -P - sum S(P') || P'' over the reduced coproduct (product = par)"""
    return dict(_antipode(P))


@lru_cache(maxsize=None)
def _e(P):
    if P == EMPTY:
        return ()
    out = {P: 1}
    for (a, b), c in dbar(P).items():
        out = vadd(out, seqv(dict(_e(a)), {b: 1}), -c)
    return tuple(sorted(out.items()))


def eul(P):
    """e(P) = P - sum e(P');P'' : the ;-primitive projection (S8). Prim has basis e(P), P ;-irreducible."""
    return dict(_e(P))


# ---------------------------------------------------------------- controls (BRIEF)


def chain(n, l="a"):
    return mk(l * n, [(i, i + 1) for i in range(n - 1)])


def antichain(n, l="a"):
    return mk(l * n, [])


def N(l="a"):
    return mk(l * 4, N_PAT)


def two_two(l="a"):
    return mk(l * 4, TWO_TWO)


def c_auto():
    """(a;a)||(a;a)||(a;a)  vs  (a;a)||((a||a);(a||a))"""
    c2 = chain(2)
    A = par(par(c2, c2), c2)
    B = par(c2, seq(antichain(2), antichain(2)))
    return A, B


def rooted_forests(n, l="a"):
    return [P for P in all_posets(n, l) if is_forest_rootmax(P)]


CONTROLS = {
    "C-lin chain4": lambda: chain(4),
    "C-anti antichain4": lambda: antichain(4),
    "C-N": lambda: N(),
    "C-auto A": lambda: c_auto()[0],
    "C-auto B": lambda: c_auto()[1],
}


if __name__ == "__main__":
    print("unlabelled counts n=0..5:", [len(all_posets(n)) for n in range(6)])
    print("S(.) =", antipode(chain(1)))
    print("delta(C2) =", delta(chain(2)))
