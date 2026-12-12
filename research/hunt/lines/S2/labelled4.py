"""S2 check 10: labelled (positionwise, fixed ground set [n]) version, n <= 4.
Rows: all strict orders on [n] that are SP (N-free); columns: all interval orders on [n];
entry [P subset of K]. Full row rank => the unlabelled statement for n (orbit sums)."""
from itertools import permutations
import observe as ob
import runs as rn

def labelled_orders(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    out = set()
    # every strict order on [n] is the image of a naturally labelled one under a permutation
    for P in ob.all_posets(n):
        for p in permutations(range(n)):
            out.add(frozenset((p[a], p[b]) for (a, b) in P))
    return sorted(out, key=lambda s: (len(s), sorted(s)))

for n in range(1, 5):
    L = labelled_orders(n)
    SP = [P for P in L if ob.is_sp(n, list(P))]
    INT = [K for K in L if ob.is_interval(n, list(K))]
    M = [[1 if P <= K else 0 for K in INT] for P in SP]
    rk = ob.rank(M)
    print(f"10. labelled n={n}: orders {len(L)}, SP {len(SP)}, interval {len(INT)}, rank {rk} "
          f"{'INJECTIVE' if rk == len(SP) else 'not injective'}")
