"""S7 checks: holes as frozen positions; live coaction; punch-holes map; Hopf-module projection.

Small exact checks only: all unlabelled posets with <= 5 elements (and all hole sets),
plus the named controls. No random testing.

Objects
  poset       (n, R)        R = frozenset of strict pairs (i, j), transitively closed
  marked      (n, R, H)     H = frozenset of hole positions (frozen: never started)
  linear combos are dicts  key -> int coefficient, keys canonical forms.
"""
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
import sys

# ---------------------------------------------------------------- basic order ops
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
def canonM(n, R, H):
    best = None
    for p in permutations(range(n)):
        k = (tuple(sorted((p[i], p[j]) for (i, j) in R)), tuple(sorted(p[h] for h in H)))
        if best is None or k < best:
            best = k
    return (n, best[0], best[1])

def canon(n, R):
    c = canonM(n, R, frozenset())
    return (c[0], c[1])

def restrict(n, R, S, H=frozenset()):
    S = sorted(S)
    ix = {x: i for i, x in enumerate(S)}
    R2 = frozenset((ix[a], ix[b]) for (a, b) in R if a in ix and b in ix)
    H2 = frozenset(ix[h] for h in H if h in ix)
    return len(S), R2, H2

def downsets(n, R):
    out = []
    for m in range(1 << n):
        D = {i for i in range(n) if m >> i & 1}
        if all(a in D for (a, b) in R if b in D):
            out.append(frozenset(D))
    return out

def upclosure(n, R, X):
    return frozenset(X) | frozenset(b for (a, b) in R if a in X)

def dunion(P, Q):
    (n, R, H), (m, S, K) = P, Q
    return (n + m, frozenset(R) | frozenset((a + n, b + n) for (a, b) in S),
            frozenset(H) | frozenset(k + n for k in K))

def components(n, R):
    parent = list(range(n))
    def f(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for (a, b) in R:
        parent[f(a)] = f(b)
    comps = {}
    for x in range(n):
        comps.setdefault(f(x), set()).add(x)
    return list(comps.values())

# ---------------------------------------------------------------- enumeration
def all_posets(N):
    """unlabelled posets with exactly n elements, n <= N, by adding a maximal element"""
    levels = {0: {(0, ())}}
    for n in range(N):
        nxt = set()
        for (_, rels) in levels[n]:
            R = frozenset(rels)
            for D in downsets(n, R):
                R2 = R | frozenset((d, n) for d in D)
                nxt.add(canon(n + 1, R2))
        levels[n + 1] = nxt
    return levels

def all_marked(levels, N):
    out = []
    for n in range(N + 1):
        for (_, rels) in sorted(levels[n]):
            R = frozenset(rels)
            seen = set()
            for k in range(n + 1):
                for H in combinations(range(n), k):
                    c = canonM(n, R, frozenset(H))
                    if c not in seen:
                        seen.add(c); out.append(c)
    return out

# ---------------------------------------------------------------- linear algebra helpers
def add(acc, d, c=1):
    for k, v in d.items():
        acc[k] = acc.get(k, 0) + c * v
        if acc[k] == 0:
            del acc[k]
    return acc

def prodM(x, y):
    """product of a hole-free combination x with a marked combination y (disjoint union)"""
    out = {}
    for (n, R), a in x.items():
        for (m, S, K), b in y.items():
            P = dunion((n, frozenset(R), frozenset()), (m, frozenset(S), frozenset(K)))
            add(out, {canonM(*P): 1}, a * b)
    return out

@lru_cache(maxsize=None)
def antipode(key):
    n, rels = key
    R = frozenset(rels)
    if n == 0:
        return {(0, ()): 1}
    out = {}
    full = frozenset(range(n))
    for D in downsets(n, R):
        if D == full:
            continue
        nD, RD, _ = restrict(n, R, D)
        nC, RC, _ = restrict(n, R, full - D)
        SD = antipode(canon(nD, RD))
        add(out, {(k[0], k[1]): v for k, v in prodM(SD, {canonM(nC, RC, frozenset()): 1}).items()}, -1)
    return out

def live(n, R, H):
    return [D for D in downsets(n, R) if not (D & H)]

def rho(m):
    """live coaction on a marked combination: sum over live D of P|D (x) (P\\D, H)"""
    out = {}
    for (n, rels, hs), c in m.items():
        R, H = frozenset(rels), frozenset(hs)
        full = frozenset(range(n))
        for D in live(n, R, H):
            a = restrict(n, R, D)
            b = restrict(n, R, full - D, H)
            add(out, {(canon(a[0], a[1]), canonM(*b)): 1}, c)
    return out

def E(key):
    """Hopf-module projection E(m) = S(m_(-1)) . m_(0)"""
    n, rels, hs = key
    R, H = frozenset(rels), frozenset(hs)
    full = frozenset(range(n))
    out = {}
    for D in live(n, R, H):
        a = restrict(n, R, D)
        b = restrict(n, R, full - D, H)
        add(out, prodM(antipode(canon(a[0], a[1])), {canonM(*b): 1}))
    return out

def Psi(key):
    n, rels, hs = key
    R, H = frozenset(rels), frozenset(hs)
    full = frozenset(range(n))
    out = {}
    for D in live(n, R, H):
        a = restrict(n, R, D)
        b = restrict(n, R, full - D, H)
        for k, v in E(canonM(*b)).items():
            add(out, {(canon(a[0], a[1]), k): 1}, v)
    return out

def ev(key):
    n, rels, hs = key
    R, H = frozenset(rels), frozenset(hs)
    full = frozenset(range(n))
    U = upclosure(n, R, H)
    L = full - U
    a = restrict(n, R, L)
    b = restrict(n, R, U, H)
    return {(canon(a[0], a[1]), canonM(*b)): 1}

def has_holefree_component(key):
    n, rels, hs = key
    return any(not (C & set(hs)) for C in components(n, frozenset(rels)))

def independent(key):
    n, rels, hs = key
    R = frozenset(rels)
    U = upclosure(n, R, frozenset(hs))
    return not any(a not in U and b in U for (a, b) in R)

# ---------------------------------------------------------------- regions (punch holes)
def set_partitions(xs):
    if not xs:
        yield []
        return
    x, rest = xs[0], xs[1:]
    for k in range(len(rest) + 1):
        for B in combinations(rest, k):
            rem = [y for y in rest if y not in B]
            for p in set_partitions(rem):
                yield [frozenset((x,) + B)] + p

def region_families(n):
    for k in range(n + 1):
        for S in combinations(range(n), k):
            for p in set_partitions(list(S)):
                yield p

def quotient(n, R, regions):
    cls = {}
    classes = []
    for r in regions:
        classes.append(r)
    covered = set().union(*regions) if regions else set()
    for x in range(n):
        if x not in covered:
            classes.append(frozenset([x]))
    for i, c in enumerate(classes):
        for x in c:
            cls[x] = i
    k = len(classes)
    Q = close(k, {(cls[a], cls[b]) for (a, b) in R if cls[a] != cls[b]})
    if any(a == b for (a, b) in Q):
        return None
    return k, Q, frozenset(range(len(regions)))

def is_module(n, R, r):
    out = [x for x in range(n) if x not in r]
    return all((((x, a) in R) == ((x, b) in R)) and (((a, x) in R) == ((b, x) in R))
               for a in r for b in r for x in out)

def is_connected(n, R, r):
    return len(components(*restrict(n, R, r)[:2])) == 1

def admissible(kind, n, R, regions):
    if kind == 'conn' and not all(is_connected(n, R, r) for r in regions):
        return False
    if kind == 'module' and not all(is_module(n, R, r) for r in regions):
        return False
    return True

def filler(n, R, regions):
    P = (0, frozenset(), frozenset())
    for r in regions:
        P = dunion(P, restrict(n, R, r))
    return canon(P[0], P[1])

def delta_m(kind, n, R):
    """punch holes: sum over admissible region families of (T/R marked) (x) filler"""
    out = []
    for regs in region_families(n):
        if not admissible(kind, n, R, regs):
            continue
        q = quotient(n, R, regs)
        if q is None:
            continue
        out.append((q, filler(n, R, regs)))
    return out

def live_identity(kind, n, R):
    full = frozenset(range(n))
    lhs = Counter()
    for (k, Q, H), fil in delta_m(kind, n, R):
        for D in live(k, Q, H):
            a = restrict(k, Q, D)
            b = restrict(k, Q, frozenset(range(k)) - D, H)
            lhs[(canon(a[0], a[1]), canonM(*b), fil)] += 1
    rhs = Counter()
    for D in downsets(n, R):
        a = restrict(n, R, D)
        nC, RC, _ = restrict(n, R, full - D)
        for (k, Q, H), fil in delta_m(kind, nC, RC):
            rhs[(canon(a[0], a[1]), canonM(k, Q, H), fil)] += 1
    return lhs, rhs

def full_identity(kind, n, R):
    """marked cointeraction (Delta (x) id) delta_m = m^{1,3}(delta_m (x) delta_m) Delta, holes kept marked"""
    full = frozenset(range(n))
    lhs = Counter()
    for (k, Q, H), fil in delta_m(kind, n, R):
        kf = frozenset(range(k))
        for D in downsets(k, Q):
            a = restrict(k, Q, D, H)
            b = restrict(k, Q, kf - D, H)
            lhs[(canonM(*a), canonM(*b), fil)] += 1
    rhs = Counter()
    for D in downsets(n, R):
        nD, RD, _ = restrict(n, R, D)
        nC, RC, _ = restrict(n, R, full - D)
        for (k1, Q1, H1), f1 in delta_m(kind, nD, RD):
            for (k2, Q2, H2), f2 in delta_m(kind, nC, RC):
                f = dunion((f1[0], frozenset(f1[1]), frozenset()), (f2[0], frozenset(f2[1]), frozenset()))
                rhs[(canonM(k1, Q1, H1), canonM(k2, Q2, H2), canon(f[0], f[1]))] += 1
    return lhs, rhs

# ---------------------------------------------------------------- main
def main():
    N = 5
    levels = all_posets(N)
    print("unlabelled posets by size:", [len(levels[n]) for n in range(N + 1)])
    marked = all_marked(levels, N)
    print("marked posets (all hole sets) <= %d: %d" % (N, len(marked)))

    # (1) live coaction: coassociativity and counit on all marked posets <= 5
    bad = 0
    for key in marked:
        n, rels, hs = key
        R, H = frozenset(rels), frozenset(hs)
        full = frozenset(range(n))
        lhs, rhs = Counter(), Counter()
        for D2 in live(n, R, H):
            a2 = restrict(n, R, D2)
            rest = canonM(*restrict(n, R, full - D2, H))
            for D1 in downsets(a2[0], a2[1]):
                x = canon(*restrict(a2[0], a2[1], D1)[:2])
                y = canon(*restrict(a2[0], a2[1], frozenset(range(a2[0])) - D1)[:2])
                lhs[(x, y, rest)] += 1
        for D1 in live(n, R, H):
            x = canon(*restrict(n, R, D1)[:2])
            b = restrict(n, R, full - D1, H)
            for D2 in live(*b):
                y = canon(*restrict(b[0], b[1], D2)[:2])
                z = canonM(*restrict(b[0], b[1], frozenset(range(b[0])) - D2, b[2]))
                rhs[(x, y, z)] += 1
        if lhs != rhs:
            bad += 1
    print("(1) live coaction coassociative on all marked <= 5:", bad == 0)

    # (2) Hopf module: antipode check, coinvariance of E, freeness/basis, reconstruction, Psi vs ev
    okS = all(sum(1 for _ in [0]) and True for _ in [0])
    for n in range(1, N + 1):
        for key in levels[n]:
            # m(S (x) id) Delta = 0 on P != 1
            R = frozenset(key[1]); full = frozenset(range(n))
            acc = {}
            for D in downsets(n, R):
                a = restrict(n, R, D); b = restrict(n, R, full - D)
                add(acc, prodM(antipode(canon(a[0], a[1])), {canonM(*b): 1}))
            if acc:
                okS = False
    print("(2a) antipode: m(S (x) id)Delta = 0 on all nonempty posets <= 5:", okS)
    coinv = recon = zero_iff = psi_iff = True
    psi_eq_count = 0
    fail_psi = []
    for key in marked:
        e = E(key)
        r = rho(e)
        if r != {((0, ()), k): v for k, v in e.items()}:
            coinv = False
        if (len(e) == 0) != has_holefree_component(key):
            zero_iff = False
        # reconstruction m = m_(-1) . E(m_(0))
        n, rels, hs = key
        R, H = frozenset(rels), frozenset(hs)
        full = frozenset(range(n))
        acc = {}
        for D in live(n, R, H):
            a = restrict(n, R, D); b = restrict(n, R, full - D, H)
            add(acc, prodM({canon(a[0], a[1]): 1}, E(canonM(*b))))
        if acc != {key: 1}:
            recon = False
        same = Psi(key) == ev(key)
        psi_eq_count += same
        if same != independent(key):
            psi_iff = False; fail_psi.append(key)
    print("(2b) rho(E m) = 1 (x) E m on all marked <= 5:", coinv)
    print("(2c) E(b) = 0 iff b has a hole-free component:", zero_iff)
    print("(2d) m = m_(-1) . E(m_(0)) on all marked <= 5:", recon)
    print("(2e) Psi(b) = ev(b) iff no live element is below a blocked one:", psi_iff,
          "(Psi = ev on %d of %d)" % (psi_eq_count, len(marked)), fail_psi[:3])

    # (3) punch-holes map is a comodule morphism: (rho (x) id) delta_m = (id (x) delta_m) Delta
    for kind in ['any', 'conn', 'module']:
        fails = []
        for n in range(N + 1):
            for key in sorted(levels[n]):
                lhs, rhs = live_identity(kind, n, frozenset(key[1]))
                if lhs != rhs:
                    fails.append((key, sum(lhs.values()), sum(rhs.values())))
        print("(3) live identity, regions=%s: holds on all posets <= 5: %s" % (kind, not fails),
              ("first failure %s" % (fails[0],)) if fails else "")

    # (4) marked full cointeraction (sharpening of C4: is connectedness needed?)
    for kind in ['any', 'conn', 'module']:
        fails = []
        for n in range(N + 1 if kind != 'module' else 5):
            for key in sorted(levels[n]):
                lhs, rhs = full_identity(kind, n, frozenset(key[1]))
                if lhs != rhs:
                    fails.append((key, sum(lhs.values()), sum(rhs.values())))
        print("(4) marked full cointeraction, regions=%s: holds: %s" % (kind, not fails),
              ("first failure %s" % (fails[0],)) if fails else "")

def fully_blocked(key):
    n, rels, hs = key
    return upclosure(n, frozenset(rels), frozenset(hs)) == frozenset(range(n))

def show(d):
    return {k: v for k, v in sorted(d.items())}

def extras():
    N = 5
    levels = all_posets(N)
    marked = all_marked(levels, N)
    # (5) coinvariant dimension (= #B_n) vs fully blocked (Hazel indeterminate finals)
    for n in range(N + 1):
        Bn = sum(1 for k in marked if k[0] == n and not has_holefree_component(k))
        Fn = sum(1 for k in marked if k[0] == n and fully_blocked(k))
        print("(5) n=%d: dim coinvariants (#B_n) = %d, fully blocked = %d" % (n, Bn, Fn))
    # (6) fill does not commute with partial evaluation
    #   R1: Delta(Fill m) vs (id (x) Fill) rho(m), m = a<h, h := b
    #   R8: mu-action: mu -> Fill(h) vs Fill(mu -> h), h := b<c
    a_h = canonM(2, frozenset({(0, 1)}), frozenset({1}))
    print("(6) rho(a<h) =", show(rho({a_h: 1})))
    ab = canonM(2, frozenset({(0, 1)}), frozenset())
    print("    Delta(a<b) as live coaction of hole-free a<b =", show(rho({ab: 1})))
    # (7) controls for the Hopf-module statement
    chain3h = canonM(3, frozenset({(0, 1), (1, 2), (0, 2)}), frozenset({2}))
    print("(7) C-lin  E(a<b<h) =", show(E(chain3h)))
    Npos = canonM(4, frozenset({(0, 2), (1, 2), (1, 3)}), frozenset({2}))
    print("    C-N    E(N, hole at the top of the Z with two lower covers) =", show(E(Npos)))
    print("    C-N    Psi == ev ?", Psi(Npos) == ev(Npos))
    root = canonM(3, frozenset({(0, 1), (0, 2)}), frozenset({1}))
    print("    C-root E(r<h, r<x) =", show(E(root)), " Psi == ev ?", Psi(root) == ev(root))
    anti = canonM(3, frozenset(), frozenset({0}))
    print("    C-anti E(h || x || y) =", show(E(anti)), " Psi == ev ?", Psi(anti) == ev(anti))

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'extras':
        extras()
    else:
        main()
