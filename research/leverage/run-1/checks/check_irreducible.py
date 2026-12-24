"""Certify the irreducibility lemma used in the series-parallel injectivity proof.

g_P(q,t) = sum over cuts D of q^|D| t^|N_D|, where N_D = min(P minus D).
g_P is monic of degree n in q, with coefficients in Z[t].

If g = A B over Q with A, B nonconstant, then A and B can be taken monic in q with coefficients in
Z[t] (Gauss). Then for every integer t0 and prime p, deg_q A is a sum of the degrees of the
irreducible factors of g(q, t0) mod p, provided that reduction is squarefree. If no degree in
1..n-1 survives over all the (t0, p) pairs tried, g is irreducible over Q. This is exact; a
polynomial that fails the test is reported "uncertified", not reducible.

Checked:
  (1) every connected series-parallel order with n <= 10, generated from terms;
  (2) every order with n <= 7 that has a series cut (this includes non-SP orders).
"""
import itertools
from collections import Counter
from math import comb
import check_psi as c

PRIMES = [p for p in range(3, 200) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
T0S = [2, 3, 5, 7, 11, -2, -3]


def g_from_f(f, n):
    """f = {(d, j): c} meaning c b^d z^j a^(n-d-j); g(q,t) = f(1, t-1, q) = {(k, j): c} for q^k t^j"""
    g = Counter()
    for (d, j), cf in f:
        for i in range(j + 1):  # (t-1)^j = sum_i C(j,i) t^i (-1)^(j-i)
            g[(d, i)] += cf * comb(j, i) * (-1) ** (j - i)
    return {k: v for k, v in g.items() if v}


def g_direct(down):
    n = len(down)
    E = (1 << n) - 1
    g = Counter()
    for D in c.downsets(down):
        R = E & ~D
        m = sum(1 for v in c.bits(R) if not (down[v] & ~D))
        g[(c.pc(D), m)] += 1
    return dict(g)


def specialise(g, n, t0, p):
    """coefficients (low to high in q) of g(q, t0) mod p"""
    co = [0] * (n + 1)
    for (k, j), cf in g.items():
        co[k] = (co[k] + cf * pow(t0, j, p)) % p
    return co


# ------------- univariate polynomials over F_p, coefficient lists low -> high

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, b, p):
    a = a[:]
    inv = pow(b[-1], p - 2, p)
    while len(trim(a)) >= len(b):
        cf = a[-1] * inv % p
        sh = len(a) - len(b)
        for i, y in enumerate(b):
            a[i + sh] = (a[i + sh] - cf * y) % p
        trim(a)
    return a


def pmulmod(a, b, f, p):
    r = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return pmod(trim(r), f, p)


def ppow(base, e, f, p):
    r, b = [1], pmod(base, f, p)
    while e:
        if e & 1:
            r = pmulmod(r, b, f, p)
        b = pmulmod(b, b, f, p)
        e >>= 1
    return r


def pgcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        a, b = b, pmod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [x * inv % p for x in a]
    return a


def pdiv(a, b, p):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    inv = pow(b[-1], p - 2, p)
    while len(trim(a)) >= len(b):
        cf = a[-1] * inv % p
        sh = len(a) - len(b)
        q[sh] = cf
        for i, y in enumerate(b):
            a[i + sh] = (a[i + sh] - cf * y) % p
        trim(a)
    return trim(q)


def deriv(a, p):
    return trim([(i * a[i]) % p for i in range(1, len(a))])


def factor_degrees(f, p):
    """degrees of the irreducible factors of a squarefree monic f over F_p (distinct-degree
    factorisation); None if f is not squarefree mod p"""
    f = trim(f[:])
    if len(pgcd(f, deriv(f, p), p)) > 1:
        return None
    degs = []
    h = [0, 1]
    d = 0
    while len(f) - 1 >= 2 * (d + 1):
        d += 1
        h = ppow(h, p, f, p)
        diff = h[:] + [0] * max(0, 2 - len(h))
        diff[1] = (diff[1] - 1) % p
        gg = pgcd(f, trim(diff), p)
        if len(gg) > 1:
            degs += [d] * ((len(gg) - 1) // d)
            f = pdiv(f, gg, p)
            h = pmod(h, f, p)
    if len(f) > 1:
        degs.append(len(f) - 1)
    return degs


def subset_sums(degs):
    s = {0}
    for d in degs:
        s |= {x + d for x in s}
    return s


def certify(g, n):
    """True if certified irreducible over Q; False if not certified"""
    if n <= 1:
        return True
    possible = set(range(1, n))
    for t0 in T0S:
        for p in PRIMES:
            co = specialise(g, n, t0, p)
            if co[n] % p == 0:
                continue
            degs = factor_degrees(co, p)
            if degs is None:
                continue
            possible &= subset_sums(degs)
            if not possible:
                return True
    return False


def main():
    print("(1) connected series-parallel orders")
    sp = c.sp_orders(10)
    for n in range(1, 11):
        conn = [(t, f) for (t, f) in sp[n] if t[0] in ("pt", "seq")]
        bad = [t for (t, f) in conn if not certify(g_from_f(f, n), n)]
        print("n=%d connected SP=%d certified irreducible=%d uncertified=%d" % (n, len(conn), len(conn) - len(bad), len(bad)))
        for t in bad[:5]:
            print("   uncertified:", t)
    print("(2) all orders with a series cut, n <= 7")
    levels = c.all_orders(7)
    for n in range(2, 8):
        withcut, nonsp, bad = 0, 0, []
        for P in levels[n]:
            g = g_direct(P)
            sizes = Counter()
            for (k, j), v in g.items():
                sizes[k] += v
            if not any(sizes[k] == 1 for k in range(1, n)):
                continue
            withcut += 1
            nonsp += c.has_N(P)
            if not certify(g, n):
                bad.append(P)
        print("n=%d orders with a series cut=%d (non-SP %d) certified=%d uncertified=%d" % (
            n, withcut, nonsp, withcut - len(bad), len(bad)))
        for P in bad[:5]:
            print("   uncertified:", c.show(P), " SP" if not c.has_N(P) else " non-SP")


if __name__ == "__main__":
    main()
