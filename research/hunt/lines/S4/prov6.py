# S4 checks, part 6: irreducibility of Z_P(x,y,z) = sum over cells x^#d y^#a z^#p for connected
# SP posets P, n <= 5 (the lemma of the conditional injectivity proof), and B-support collisions.
import itertools
from prov import posets, M, show
from prov3 import nfree

def connected(P):
    n, rel = P
    adj = {i: set() for i in range(n)}
    for a, b in rel:
        adj[a].add(b); adj[b].add(a)
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v); st.append(v)
    return len(seen) == n

def Z(P):
    return {(k[2], k[3], k[4]): v for k, v in M(P, 'full').items()}

def spec(Zp, n, c):
    # f(x) = Z(x, c, 1), coefficients low -> high
    f = [0] * (n + 1)
    for (i, j, k), v in Zp.items():
        f[i] += v * c ** j
    return f

def peval(f, t): return sum(a * t ** i for i, a in enumerate(f))

def divides(g, f):
    # monic g divides f over Z ?
    f = f[:]
    dg = len(g) - 1
    for d in range(len(f) - 1, dg - 1, -1):
        q = f[d]
        if q:
            for i in range(dg + 1):
                f[d - dg + i] -= q * g[i]
    return all(a == 0 for a in f)

def divisors(m):
    m = abs(m)
    return [d for d in range(1, m + 1) if m % d == 0] if m else []

def irreducible_monic(f):
    n = len(f) - 1
    assert f[-1] == 1
    for r in range(-abs(f[0]) - 1, abs(f[0]) + 2):   # integer roots (monic => rational roots are integers)
        if peval(f, r) == 0:
            return False
    if n >= 4:
        f0, f1 = peval(f, 0), peval(f, 1)
        for d0 in divisors(f0):
            for s0 in (1, -1):
                for d1 in divisors(f1):
                    for s1 in (1, -1):
                        c = s0 * d0; b = s1 * d1 - 1 - c
                        if divides([c, b, 1], f):
                            return False
    return True

for n in range(2, 6):
    res = []
    for P in posets(n):
        if nfree(P) and connected(P):
            Zp = Z(P)
            ok = any(irreducible_monic(spec(Zp, n, c)) for c in (1, 2, 3, 5))
            res.append(ok)
            if not ok:
                print("   no irreducible specialisation found:", show(P))
    print(f"n={n}: connected SP posets {len(res)}, Z certified irreducible {sum(res)}")

# B-support (set semantics: which (#d,#a,#p) occur) collisions among SP posets
for n in range(2, 6):
    g = {}
    for P in posets(n):
        if nfree(P):
            g.setdefault(frozenset(Z(P)), []).append(P)
    print(f"n={n}: SP posets {sum(len(v) for v in g.values())}, distinct B-supports {len(g)}")
