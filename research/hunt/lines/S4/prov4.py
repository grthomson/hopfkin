# S4 checks, part 4: status matrices on the series-parallel sub-bialgebra H_SP (span of N-free posets).
# (i) set-injectivity, (ii) linear kernel, (iii) coideal test on the kernel; SP-SP collisions in 'x' mode.
import itertools
from prov import posets, M, show, coideal_test
from prov3 import nfree
from prov2 import frz

for mode in ['full', 'x', 'one']:
    for n in range(1, 6):
        SP = [P for P in posets(n) if nfree(P)]
        vals = {frz(M(P, mode)) for P in SP}
        dk, db, ker, bad = coideal_test(SP, mode)
        print(f"mode={mode} n={n}: #SP={len(SP)}, distinct values={len(vals)}, dim ker on H_SP={dk}, non-coideal kernel vectors={db}")
        if mode == 'full' and dk and n <= 5:
            for v in ker[:2]:
                print("   kernel vector:", [(str(c), show(SP[j])) for j, c in enumerate(v) if c != 0])
SP5 = [P for P in posets(5) if nfree(P)]
g = {}
for P in SP5:
    g.setdefault(frz(M(P, 'x')), []).append(P)
print("SP-SP collisions in mode x (n=5):")
for v in g.values():
    if len(v) > 1:
        print("  ", [show(P) for P in v])
