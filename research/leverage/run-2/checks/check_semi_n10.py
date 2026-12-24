"""Seed 2: is the pause polynomial f injective on semiorders with n = 10? Reuses run-1 check_psi.py
(semiorders as natural unit interval orders, one per Dyck path; f computed from all down-sets)."""
import sys, time
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
import check_psi as c
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
t0 = time.time()
E = (1 << N) - 1
groups = defaultdict(list)
cnt = 0
for m, d in c.semiorders(N):
    groups[c.fpoly(d, E)].append(m)
    cnt += 1
coll = [g for g in groups.values() if len(g) > 1]
print("n=%d semiorders=%d distinct f=%d colliding classes=%d (%.1fs)" % (N, cnt, len(groups), len(coll), time.time() - t0))
for g in coll[:5]:
    print("   collide:", g)
