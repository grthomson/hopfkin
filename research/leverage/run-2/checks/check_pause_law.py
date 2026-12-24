"""Seed 8: the pause law at larger sizes.

For orders X, Y, Z (nonempty) and W, with P = (X;Y;Z) || W and P_{D,I} as in check_fifo_gap.py:
    P == sum over pauses (D,I) of W of (-1)^{|I-D|} P_{D,I}     modulo K_Semi  (unit timetables).
Checked: every W with |W| <= 4, every X, Y, Z (any orders) with |X|+|Y|+|Z|+|W| <= 7.
Controls: (i) all nested pairs D <= I with sign (-1)^{|I-D|}; (ii) the pause law modulo K_Int (ST rung):
expected to FAIL (the 3+1 generator is not in K_Int).
"""
import sys, time
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-2/checks")
import check_psi as c
import check_fifo_laws as F
import check_fifo_gap as G

NMAX = 7
t0 = time.time()
levels = c.all_orders(NMAX)

def proj(vec, pi):
    out = {}
    for K, v in vec.items():
        F.vadd(out, dict(pi(K)), v)
    return out

stats = {}
for W in [W for k in range(1, 5) for W in levels[k]]:
    for tot in range(3, NMAX - len(W) + 1):
        for a in range(1, tot - 1):
            for b in range(1, tot - a):
                cc = tot - a - b
                if cc < 1:
                    continue
                for X in levels[a]:
                    for Y in levels[b]:
                        for Z in levels[cc]:
                            lhs = F.par(F.seq(F.seq(X, Y), Z), W)
                            for mode in ("pauses/Semi", "allpairs/Semi", "pauses/Int"):
                                vec = {lhs: 1}
                                for (D, I, k) in G.pauses(W, mode.startswith("pauses")):
                                    F.vadd(vec, {G.glue(X, Y, Z, W, D, I): 1}, -((-1) ** k))
                                pi = F.pi_int if mode.endswith("Int") else F.pi_semi
                                t, bad = stats.get(mode, (0, 0))
                                stats[mode] = (t + 1, bad + (1 if proj(vec, pi) else 0))
for mode, (t, bad) in stats.items():
    print("%-14s instances=%d failures=%d" % (mode, t, bad))
print("(%.1fs)" % (time.time() - t0))
