# S4 checks: status matrices as provenance. Small: unlabelled posets n <= 5 plus the controls.
# Statuses coded d=0 < a=1 < p=2. A cell is a map f: P -> {0,1,2} with x<y => f(x)<=f(y) and
# not (f(x)=f(y)=1)  (allowed pairs dd, da, dp, ap, pp).
import itertools
from fractions import Fraction
from collections import Counter, defaultdict
import sys

def closure(n, rel):
    r = set(rel)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(r):
            for (c, d) in list(r):
                if b == c and (a, d) not in r:
                    r.add((a, d)); changed = True
    return frozenset(r)

def canon(n, rel):
    best = None
    for perm in itertools.permutations(range(n)):
        key = tuple(sorted((perm[a], perm[b]) for (a, b) in rel))
        if best is None or key < best:
            best = key
    return (n, best)

def posets(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    out = []
    for mask in range(1 << len(pairs)):
        rel = frozenset(p for k, p in enumerate(pairs) if mask >> k & 1)
        if closure(n, rel) != rel:
            continue
        c = canon(n, rel)
        if c not in seen:
            seen.add(c); out.append(c)
    return out

def restrict(P, S):
    n, rel = P
    S = sorted(S)
    idx = {x: i for i, x in enumerate(S)}
    r = frozenset((idx[a], idx[b]) for (a, b) in rel if a in idx and b in idx)
    return canon(len(S), r)

def downsets(P):
    n, rel = P
    out = []
    for mask in range(1 << n):
        D = {i for i in range(n) if mask >> i & 1}
        if all((a in D) or (b not in D) for (a, b) in rel):
            out.append(frozenset(D))
    return out

ALLOWED = {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)}

def cells(P, allowed=ALLOWED):
    n, rel = P
    for f in itertools.product(range(3), repeat=n):
        if all((f[a], f[b]) in allowed for (a, b) in rel):
            yield f

# status matrix with various gradings, as a Counter over keys (an element of N[S][x...]).
def M(P, mode='full'):
    n, rel = P
    if n == 0:
        return Counter({('e',): 1})
    c = Counter()
    for f in cells(P):
        lo, hi = min(f), max(f)
        nd, na, npd = f.count(0), f.count(1), f.count(2)
        if mode == 'full':
            k = (lo, hi, nd, na, npd)
        elif mode == 'x':
            k = (n, lo, hi, na)
        elif mode == 'one':
            k = (n, lo, hi)
        elif mode == 'nomark':
            k = (nd, na, npd)
        c[k] += 1
    return c

# ---------- linear algebra over Q ----------
def nullspace(rows, ncols):
    # rows: list of dict col->value ; returns basis of {v : rows . v = 0}
    A = [[Fraction(r.get(j, 0)) for j in range(ncols)] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = None
        for i in range(r, len(A)):
            if A[i][c] != 0:
                p = i; break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A):
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [Fraction(0)] * ncols
        v[fc] = Fraction(1)
        for i, pc in enumerate(piv):
            v[pc] = -A[i][fc]
        basis.append(v)
    return basis

def coprod_image(P, mode):
    # (M (x) M) Delta(P) as a Counter over pairs of keys
    n, rel = P
    out = Counter()
    for D in downsets(P):
        A = M(restrict(P, D), mode)
        B = M(restrict(P, set(range(n)) - D), mode)
        for ka, va in A.items():
            for kb, vb in B.items():
                out[(ka, kb)] += va * vb
    return out

def coideal_test(Ps, mode):
    keys = sorted({k for P in Ps for k in M(P, mode)}, key=str)
    kidx = {k: i for i, k in enumerate(keys)}
    rows = defaultdict(dict)
    for j, P in enumerate(Ps):
        for k, v in M(P, mode).items():
            rows[kidx[k]][j] = v
    ker = nullspace(list(rows.values()), len(Ps))
    bad = []
    for v in ker:
        tot = Counter()
        for j, cf in enumerate(v):
            if cf != 0:
                for k, val in coprod_image(Ps[j], mode).items():
                    tot[k] += cf * val
        tot = {k: x for k, x in tot.items() if x != 0}
        if tot:
            bad.append(v)
    return len(ker), len(bad), ker, bad

def show(P):
    return f"n={P[0]} rel={list(P[1])}"

if __name__ == '__main__':
    allP = {n: posets(n) for n in range(6)}
    print("poset counts", {n: len(v) for n, v in allP.items()})
    for mode in ['full', 'x', 'one']:
        for n in range(1, 6):
            dk, db, ker, bad = coideal_test(allP[n], mode)
            print(f"mode={mode} n={n}: dim ker M_n = {dk}, kernel vectors with (M(x)M)Delta != 0: {db}")
            if db and n <= 4:
                v = bad[0]
                print("   first bad kernel vector:",
                      [(str(c), show(allP[n][j])) for j, c in enumerate(v) if c != 0])
