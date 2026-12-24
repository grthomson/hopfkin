"""Seed 3 (Conjecture 7): extend run-1's exact irreducibility certificate to connected series-parallel
orders with n = 11 (all of them have a series cut). Reuses run-1 check_irreducible.py unchanged."""
import sys, time
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
import check_psi as c
import check_irreducible as ci
N = int(sys.argv[1]) if len(sys.argv) > 1 else 11
t0 = time.time()
sp = c.sp_orders(N)
conn = [(t, f) for (t, f) in sp[N] if t[0] in ("pt", "seq")]
print("n=%d SP orders=%d connected=%d (generated in %.1fs)" % (N, len(sp[N]), len(conn), time.time() - t0))
bad = [t for (t, f) in conn if not ci.certify(ci.g_from_f(f, N), N)]
print("n=%d connected SP=%d certified irreducible=%d uncertified=%d (%.1fs)" % (
    N, len(conn), len(conn) - len(bad), len(bad), time.time() - t0))
for t in bad[:5]:
    print("   uncertified:", t)
