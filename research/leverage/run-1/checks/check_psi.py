"""Bounded checks for generalising run-1 card 01. The user authorised sizes beyond the brief's 5.

(A) Is the pause polynomial f injective on series-parallel (SP) orders and on semiorders?
    - all orders with n <= 7 (canonical enumeration);
    - SP orders with n <= 10, generated from series/parallel terms using the card's product laws;
    - semiorders with n <= 9, as natural unit interval orders (one per Dyck path).
(B) The compositional lift Psi_f : H -> QSh(Q[a,z,b]),
        Psi_f(P) = sum over strict chains of cuts 0 = D_0 < D_1 < ... < D_k = E
                   of f(layer_1) (x) ... (x) f(layer_k).
    Compare collisions among all orders with n <= 7 for: f; L2 = (f (x) f) Delta;
    Gessel's K_P; and Psi_f. Psi_f determines both f and K_P.
    Psi_f is computed exactly only on orders that collide in f, L2 and K_P together.

All arithmetic is exact over the integers. A polynomial homogeneous of degree s in (a, z, b) is stored
as {(d, j): c}, meaning c * b^d z^j a^(s-d-j).

An order on {0..n-1} is a tuple `down` of bitmasks: down[v] is the set of strict predecessors of v,
transitively closed.
"""
import itertools
import sys
import time
from collections import Counter, defaultdict
from math import comb


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def pc(m):
    return bin(m).count("1")


# ------------------------------------------------------------------ canonical forms and enumeration


def ups_of(down):
    up = [0] * len(down)
    for v, dv in enumerate(down):
        for u in bits(dv):
            up[u] |= 1 << v
    return up


def _compress(vals):
    idx = {x: i for i, x in enumerate(sorted(set(vals)))}
    return [idx[x] for x in vals]


def canon(down):
    """Canonical form under relabelling: invariant colour refinement, then the least encoding
    over all relabellings that respect the colour classes."""
    n = len(down)
    if n == 0:
        return ()
    up = ups_of(down)
    col = _compress([(pc(down[v]), pc(up[v])) for v in range(n)])
    while True:
        new = _compress([(col[v], tuple(sorted(col[u] for u in bits(down[v]))),
                          tuple(sorted(col[w] for w in bits(up[v])))) for v in range(n)])
        stable = len(set(new)) == len(set(col))
        col = new
        if stable:
            break
    classes = defaultdict(list)
    for v in range(n):
        classes[col[v]].append(v)
    best = None
    for combo in itertools.product(*[itertools.permutations(classes[k]) for k in sorted(classes)]):
        order = [v for grp in combo for v in grp]
        pos = [0] * n
        for i, v in enumerate(order):
            pos[v] = i
        enc = tuple(sum(1 << pos[u] for u in bits(down[order[i]])) for i in range(n))
        if best is None or enc < best:
            best = enc
    return best


def downsets(down, S=None):
    """down-sets of the induced order on the vertex set S (default: everything)"""
    full = (1 << len(down)) - 1 if S is None else S
    out = []
    T = full
    while True:
        if all(not (down[v] & full & ~T) for v in bits(T)):
            out.append(T)
        if T == 0:
            break
        T = (T - 1) & full
    return out


def all_orders(nmax):
    """levels[n] = sorted canonical forms of all orders on n elements.
    Every order arises from a smaller one by adding a maximal element above a down-set."""
    levels = [[()]]
    for _ in range(nmax):
        new = set()
        for P in levels[-1]:
            for D in downsets(P):
                new.add(canon(P + (D,)))
        levels.append(sorted(new))
    return levels


# ------------------------------------------------------------------ classes


def comparable(down, u, v):
    return (down[v] >> u) & 1 or (down[u] >> v) & 1


def has_N(down):
    n = len(down)
    for c in range(n):
        for d in range(n):
            if d == c or comparable(down, c, d):
                continue
            for b in bits(down[c] & down[d]):
                for a in bits(down[c] & ~down[d]):
                    if a != b and not comparable(down, a, b):
                        return True
    return False


def has_22(down):
    rel = [(a, b) for b in range(len(down)) for a in bits(down[b])]
    for (a, b), (c, d) in itertools.combinations(rel, 2):
        if len({a, b, c, d}) == 4 and not any(comparable(down, x, y) for x in (a, b) for y in (c, d)):
            return True
    return False


def has_31(down):
    n = len(down)
    for z in range(n):
        for y in bits(down[z]):
            for x in bits(down[y]):
                for w in range(n):
                    if w not in (x, y, z) and not any(comparable(down, w, t) for t in (x, y, z)):
                        return True
    return False


def is_forest_rootmax(down):
    up = ups_of(down)
    for u in range(len(down)):
        covers = [v for v in bits(up[u]) if not (down[v] & up[u])]
        if len(covers) > 1:
            return False
    return True


def is_connected(down):
    n = len(down)
    if n == 0:
        return False
    up = ups_of(down)
    seen, stack = 1, [0]
    while stack:
        u = stack.pop()
        nb = (down[u] | up[u]) & ~seen
        for v in bits(nb):
            seen |= 1 << v
            stack.append(v)
    return seen == (1 << n) - 1


# ------------------------------------------------------------------ invariants


def fpoly(down, S):
    """pause polynomial of the induced order on S, as frozenset of ((d, j), c)"""
    poly = Counter()
    for T in downsets(down, S):
        R = S & ~T
        m = sum(1 for v in bits(R) if not (down[v] & S & ~T))
        d = pc(T)
        for j in range(m + 1):
            poly[(d, j)] += comb(m, j)
    return frozenset(poly.items())


def L2(down):
    """(f (x) f) Delta, exactly: keys (|D|, d1, j1, d2, j2)"""
    E = (1 << len(down)) - 1
    acc = Counter()
    for D in downsets(down):
        s1 = pc(D)
        f1, f2 = fpoly(down, D), fpoly(down, E & ~D)
        for (k1, c1) in f1:
            for (k2, c2) in f2:
                acc[(s1,) + k1 + k2] += c1 * c2
    return frozenset(acc.items())


def Kkey(down):
    """Gessel's K_P for a natural labelling, as the multiset of descent sets of linear extensions"""
    n = len(down)
    order = sorted(range(n), key=lambda v: (pc(down[v]), v))  # a linear extension
    omega = [0] * n
    for i, v in enumerate(order):
        omega[v] = i
    dp = {(0, -1): Counter({0: 1})}
    for step in range(n):
        nd = defaultdict(Counter)
        for (mask, last), cnt in dp.items():
            for v in range(n):
                if (mask >> v) & 1 or (down[v] & ~mask):
                    continue
                db = (1 << (step - 1)) if last >= 0 and omega[last] > omega[v] else 0
                tgt = nd[(mask | (1 << v), v)]
                for dsc, c in cnt.items():
                    tgt[dsc | db] += c
        dp = nd
    total = Counter()
    for cnt in dp.values():
        total.update(cnt)
    return frozenset(total.items())


def Psi(down):
    """exact Psi_f: keys are tuples of layer monomials (s, d, j)"""
    E = (1 << len(down)) - 1
    fc, memo = {}, {}

    def fp(S):
        if S not in fc:
            fc[S] = fpoly(down, S)
        return fc[S]

    def G(U):
        if U == 0:
            return Counter({(): 1})
        if U in memo:
            return memo[U]
        acc = Counter()
        for Dp in downsets(down, U):
            if Dp == 0:
                continue
            s1 = pc(Dp)
            rest = G(U & ~Dp)
            for (k1, c1) in fp(Dp):
                key1 = (s1,) + k1
                for kr, cr in rest.items():
                    acc[(key1,) + kr] += c1 * cr
        memo[U] = acc
        return acc

    return frozenset(G(E).items())


# ------------------------------------------------------------------ SP orders from terms


PT = frozenset({(0, 0): 1, (0, 1): 1, (1, 0): 1}.items())  # a + z + b


def pmul(f, g):
    out = Counter()
    for (k1, c1) in f:
        for (k2, c2) in g:
            out[(k1[0] + k2[0], k1[1] + k2[1])] += c1 * c2
    return frozenset((k, c) for k, c in out.items() if c)


def pseq(f, sf, g, sg):
    """f_{P;Q} = a^|Q| f_P + b^|P| f_Q - b^|P| a^|Q|"""
    out = Counter(dict(f))
    for (d, j), c in g:
        out[(d + sf, j)] += c
    out[(sf, 0)] -= 1
    return frozenset((k, c) for k, c in out.items() if c)


def sp_orders(nmax):
    """sp[n] = list of (term, f) for all SP orders of size n (each isomorphism class once)"""
    conn = {1: [("pt", PT)]}  # connected (point or series-decomposable)
    disc = {1: []}            # disconnected

    def sind(s):  # series-indecomposable
        return conn[1] if s == 1 else disc[s]

    def compositions(n, kmin):
        for k in range(kmin, n + 1):
            for cuts in itertools.combinations(range(1, n), k - 1):
                parts = [b - a for a, b in zip((0,) + cuts, cuts + (n,))]
                yield parts

    for n in range(2, nmax + 1):
        # disconnected: multisets of >= 2 connected components, total size n
        dl = []

        def rec(rem, maxkey, acc):
            if rem == 0:
                if len(acc) >= 2:
                    f = acc[0][2]
                    for comp in acc[1:]:
                        f = pmul(f, comp[2])
                    dl.append((("par", tuple(c[1] for c in acc)), f))
                return
            for s in range(min(rem, maxkey[0]), 0, -1):
                cands = conn[s]
                top = maxkey[1] if s == maxkey[0] else len(cands) - 1
                for i in range(top, -1, -1):
                    rec(rem - s, (s, i), acc + [(s, cands[i][0], cands[i][1])])

        rec(n, (n - 1, len(conn[n - 1]) - 1 if n - 1 in conn else 0), [])
        disc[n] = dl
        cl = []
        for parts in compositions(n, 2):
            for choice in itertools.product(*[sind(s) for s in parts]):
                f, sf = choice[0][1], parts[0]
                for (t, g), sg in zip(choice[1:], parts[1:]):
                    f = pseq(f, sf, g, sg)
                    sf += sg
                cl.append((("seq", tuple(c[0] for c in choice)), f))
        conn[n] = cl
    return {n: conn[n] + disc[n] for n in range(1, nmax + 1)}


# ------------------------------------------------------------------ semiorders from Dyck paths


def semiorders(n):
    """natural unit interval orders: m weakly increasing, m[i] >= i; i < j iff j > m[i]"""
    def rec(i, lo):
        if i == n:
            yield ()
            return
        for mi in range(max(lo, i), n):
            for rest in rec(i + 1, mi):
                yield (mi,) + rest
    for m in rec(0, 0):
        yield m, tuple(sum(1 << i for i in range(j) if m[i] < j) for j in range(n))


# ------------------------------------------------------------------ main


def groups(items, key):
    g = defaultdict(list)
    for x in items:
        g[key(x)].append(x)
    return [v for v in g.values() if len(v) > 1]


def show(down):
    return "{" + ",".join("%d<%d" % (u, v) for v in range(len(down)) for u in bits(down[v])) + "}"


def main():
    t0 = time.time()
    NMAX = 7
    levels = all_orders(NMAX)
    print("orders by size:", [len(l) for l in levels], " expected [1, 1, 2, 5, 16, 63, 318, 2045]")
    print("enumeration %.1fs" % (time.time() - t0))

    print("\n=== (A) injectivity of f on classes, all orders n <= %d" % NMAX)
    print("n | orders | f-classes>1 | in SP | in semiorders | in interval | in forests | classes with no SP member")
    allinfo = {}
    for n in range(1, NMAX + 1):
        E = (1 << n) - 1
        info = []
        for P in levels[n]:
            sp = not has_N(P)
            i22 = has_22(P)
            semi = (not i22) and (not has_31(P))
            info.append(dict(P=P, f=fpoly(P, E), sp=sp, semi=semi, interval=not i22,
                             forest=is_forest_rootmax(P), tree=is_forest_rootmax(P) and is_connected(P)))
        allinfo[n] = info
        fg = groups(info, lambda x: x["f"])
        within = lambda cls: sum(1 for g in fg if sum(x[cls] for x in g) > 1)
        nosp = sum(1 for g in fg if not any(x["sp"] for x in g))
        print("%d | %d | %d | %d | %d | %d | %d | %d" % (n, len(info), len(fg), within("sp"), within("semi"),
                                                    within("interval"), within("forest"), nosp))
        for g in fg:
            if sum(x["semi"] for x in g) > 1:
                print("   semiorder collision:", [show(x["P"]) for x in g if x["semi"]])
            if sum(x["sp"] for x in g) > 1:
                print("   SP collision:", [show(x["P"]) for x in g if x["sp"]])
        print("   counts: SP=%d semiorders=%d interval=%d forests=%d" % (
            sum(x["sp"] for x in info), sum(x["semi"] for x in info),
            sum(x["interval"] for x in info), sum(x["forest"] for x in info)))
    print("(%.1fs)" % (time.time() - t0))

    print("\n=== (A') SP orders from terms, n <= 10")
    sp = sp_orders(10)
    for n in range(1, 11):
        fs = Counter(f for _, f in sp[n])
        print("n=%d SP orders=%d distinct f=%d" % (n, len(sp[n]), len(fs)))
        if n <= NMAX:
            enum = Counter(x["f"] for x in allinfo[n] if x["sp"])
            print("     cross-check with enumeration:", "OK" if enum == fs else "MISMATCH")
    print("(%.1fs)" % (time.time() - t0))

    print("\n=== (A'') semiorders from Dyck paths, n <= 9")
    for n in range(1, 10):
        E = (1 << n) - 1
        so = list(semiorders(n))
        if n <= NMAX:
            cs = {canon(d) for _, d in so}
            enum = {x["P"] for x in allinfo[n] if x["semi"]}
            print("n=%d: %d Dyck-path orders, %d distinct, match enumeration: %s"
                  % (n, len(so), len(cs), cs == enum))
        fg = groups(so, lambda md: fpoly(md[1], E))
        real = [g for g in fg if len({canon(d) for _, d in g}) > 1]
        print("n=%d semiorders=%d f-collision classes (non-isomorphic)=%d" % (n, len(so), len(real)))
        for g in real[:5]:
            print("   collide:", [m for m, _ in g])
    print("(%.1fs)" % (time.time() - t0))

    print("\n=== (B) compositional lift, all orders n <= %d" % NMAX)
    print("n | f-cl | L2-cl | K-cl | f&L2&K-cl | Psi-cl | K-cl within SP | K-cl within forests")
    for n in range(1, NMAX + 1):
        info = allinfo[n]
        for x in info:
            x["L2"] = L2(x["P"])
            x["K"] = Kkey(x["P"])
        fg = groups(info, lambda x: x["f"])
        lg = groups(info, lambda x: x["L2"])
        kg = groups(info, lambda x: x["K"])
        jg = groups(info, lambda x: (x["f"], x["L2"], x["K"]))
        pg = []
        for g in jg:
            for x in g:
                x["Psi"] = Psi(x["P"])
            pg += groups(g, lambda x: x["Psi"])
        ksp = sum(1 for g in kg if sum(x["sp"] for x in g) > 1)
        kfo = sum(1 for g in kg if sum(x["forest"] for x in g) > 1)
        print("%d | %d | %d | %d | %d | %d | %d | %d" % (n, len(fg), len(lg), len(kg), len(jg), len(pg), ksp, kfo))
        for g in kg:
            print("   K-collision:", [show(x["P"]) + (" SP" if x["sp"] else "") for x in g],
                  " separated by L2:", len({x["L2"] for x in g}) == len(g),
                  " by Psi:", len({x.get("Psi") or Psi(x["P"]) for x in g}) == len(g))
        for g in pg:
            print("   Psi-collision:", [show(x["P"]) for x in g])
    print("(%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
