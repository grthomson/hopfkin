"""Seed 8: how many new primitive FIFO laws does each degree need?

K_n := K_Semi cap span(SP_n) (exact rational kernel of pi_Semi on SP_n).
C_n := span of r || T, T ; r, r ; T over r in K_k (k < n) and T in SP_{n-k}  (the context closure of all
       lower-degree laws).
new(n) = dim K_n - dim (C_n + block-3+1-law instances of degree n).
Also re-checks, at n = NMAX, injectivity of the ST (interval) projection on span(SP_n) (exact if full rank).
"""
import sys
import time
from math import gcd

sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-2/checks")
import check_psi as c  # noqa: E402
import check_fifo_laws as F  # noqa: E402
import check_fifo_gap as G  # noqa: E402

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7


def main():
    t0 = time.time()
    levels = c.all_orders(NMAX)
    sp = {n: [P for P in levels[n] if not c.has_N(P)] for n in range(NMAX + 1)}
    semi = {n: [P for P in levels[n] if F.is_semi(P)] for n in range(NMAX + 1)}
    intv = {n: [P for P in levels[n] if F.is_interval(P)] for n in range(NMAX + 1)}
    r = F.rank(dict(F.pi_int(P)) for P in sp[NMAX])
    print("ST injectivity on SP_%d: |SP|=%d |Int|=%d rank=%d injective=%s (%.1fs)" % (
        NMAX, len(sp[NMAX]), len(intv[NMAX]), r, r == len(sp[NMAX]), time.time() - t0))
    K = {}
    for n in range(1, NMAX + 1):
        rk, ker = G.exact_rank_and_kernel([dict(F.pi_semi(P)) for P in sp[n]], None)
        K[n] = []
        for t in ker:
            den = 1
            for x in t.values():
                den = den * x.denominator // gcd(den, x.denominator)
            K[n].append({sp[n][i]: int(x * den) for i, x in t.items()})
        cand = []
        for k in range(1, n):
            for rel in K[k]:
                for T in sp[n - k]:
                    for op in (lambda u: F.par(u, T), lambda u: F.seq(T, u), lambda u: F.seq(u, T)):
                        out = {}
                        for P, v in rel.items():
                            F.vadd(out, {op(P): 1}, v)
                        cand.append(out)
        cand_ctx = list(cand)
        for a in range(1, n - 1):
            for b in range(1, n - a):
                cc = n - 1 - a - b
                if cc < 1:
                    continue
                for X in sp[a]:
                    for Y in sp[b]:
                        for Z in sp[cc]:
                            cand.append(G.lawv(X, Y, Z, F.PT))
        dctx = F.rank(cand_ctx) if cand_ctx else 0
        dall = F.rank(cand) if cand else 0
        print("n=%d |SP|=%d |Semi|=%d rank pi=%d dim K_n=%d  contexts=%d  contexts+block-3+1=%d  new=%d  (%.1fs)" % (
            n, len(sp[n]), len(semi[n]), rk, len(K[n]), dctx, dall, len(K[n]) - dall, time.time() - t0))


if __name__ == "__main__":
    main()
