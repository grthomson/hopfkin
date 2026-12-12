"""S2: derivative observations of pomset series as extension matrices.

A run-observation class Q (chains = interleavings / letter derivatives, weak orders = step
derivatives, interval orders = ST / Cell-machine runs) sends a finite poset P (one label) to
the vector ext(P, Q) = #{bijections phi : P -> Q with x <_P y => phi x <_Q phi y}, Q ranging over
iso types in the class. (The run series of P in the observation alphabet has exactly these
coefficients, column per word, columns of equal iso type identical; see derivations.md.)
We compute exact ranks over Q for posets with n <= 5 elements, restricted to row classes
(all posets, SP = N-free, forests), plus the C-auto pair at n = 6.
Small exact enumeration only; no random testing.
"""
from fractions import Fraction
from itertools import permutations, combinations
import sys

def closure_ok(n, rel):
    s = set(rel)
    for (a, b) in rel:
        for (c, d) in rel:
            if b == c and (a, d) not in s:
                return False
    return True

def canon(n, rel):
    best = None
    for p in permutations(range(n)):
        key = tuple(sorted((p[a], p[b]) for (a, b) in rel))
        if best is None or key < best:
            best = key
    return best

def all_posets(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    for m in range(1 << len(pairs)):
        rel = [pairs[k] for k in range(len(pairs)) if m >> k & 1]
        if closure_ok(n, rel):
            seen.add(canon(n, rel))
    return sorted(seen, key=lambda r: (len(r), r))

def lt(rel):
    return set(rel)

def has_induced(n, rel, pat_n, pat):
    s = lt(rel)
    pats = set(pat)
    for sub in permutations(range(n), pat_n):
        ok = True
        for i in range(pat_n):
            for j in range(pat_n):
                if i != j and (((sub[i], sub[j]) in s) != ((i, j) in pats)):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False

N_PAT = [(0, 2), (1, 2), (1, 3)]       # a<c, b<c, b<d
TWO_TWO = [(0, 1), (2, 3)]

def is_sp(n, rel):
    return n < 4 or not has_induced(n, rel, 4, N_PAT)

def is_interval(n, rel):
    return n < 4 or not has_induced(n, rel, 4, TWO_TWO)

def is_weak(n, rel):
    # incomparability transitive  <=> no induced 1+2 (a<b, c incomparable to both)
    return n < 3 or not has_induced(n, rel, 3, [(0, 1)])

def is_chain(n, rel):
    return len(rel) == n * (n - 1) // 2

def is_forest_rootmax(n, rel):
    # each element has at most one upper cover
    s = lt(rel)
    for x in range(n):
        ups = [y for y in range(n) if (x, y) in s]
        covers = [y for y in ups if not any((y2, y) in s for y2 in ups if y2 != y)]
        if len(covers) > 1:
            return False
    return True

def ext(n, P, Q):
    q = lt(Q)
    c = 0
    for phi in permutations(range(n)):
        if all((phi[a], phi[b]) in q for (a, b) in P):
            c += 1
    return c

def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    if not M:
        return 0
    r = 0
    cols = len(M[0])
    for c in range(cols):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def kernel(rows):
    """left kernel: vectors k with sum k_i rows_i = 0 (exact, rational)."""
    m = len(rows)
    T = [[Fraction(rows[i][j]) for i in range(m)] for j in range(len(rows[0]))]  # transpose
    # solve T k = 0
    A = [r[:] for r in T]
    piv_cols = []
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, len(A)):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    free = [c for c in range(m) if c not in piv_cols]
    basis = []
    for fcol in free:
        k = [Fraction(0)] * m
        k[fcol] = Fraction(1)
        for i, pc in enumerate(piv_cols):
            k[pc] = -A[i][fcol]
        basis.append(k)
    return basis

def name(n, rel):
    return "{" + ",".join(f"{a}<{b}" for a, b in rel) + "}"

def main():
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for n in range(1, maxn + 1):
        Ps = all_posets(n)
        SP = [P for P in Ps if is_sp(n, P)]
        FO = [P for P in Ps if is_forest_rootmax(n, P)]
        INT = [P for P in Ps if is_interval(n, P)]
        WK = [P for P in Ps if is_weak(n, P)]
        CH = [P for P in Ps if is_chain(n, P)]
        print(f"n={n}: posets {len(Ps)}, SP {len(SP)}, forests {len(FO)}, "
              f"interval {len(INT)}, weak {len(WK)}, chains {len(CH)}")
        for cname, cols in [("chains(letters)", CH), ("weak(steps)", WK), ("interval(ST/Cell)", INT)]:
            for rname, rows in [("all", Ps), ("SP", SP), ("forests", FO)]:
                Mx = [[ext(n, P, Q) for Q in cols] for P in rows]
                rk = rank(Mx)
                print(f"   obs {cname:18s} rows {rname:8s}: {len(rows):3d} rows, rank {rk:3d}"
                      f"  {'INJECTIVE' if rk == len(rows) else 'not injective'}")
        if n == 4 or n == 5:
            Mx = [[ext(n, P, Q) for Q in INT] for P in Ps]
            ker = kernel(Mx)
            print(f"   ST kernel on all posets, n={n}: dim {len(ker)}")
            for k in ker[:4]:
                terms = [(k[i], Ps[i]) for i in range(len(Ps)) if k[i] != 0]
                print("     ", " + ".join(f"({c}){name(n, P)}{'' if is_sp(n,P) else '[nonSP]'}" for c, P in terms))

if __name__ == "__main__":
    main()
