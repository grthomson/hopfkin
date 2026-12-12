"""S2 check 11: step-observation kernel on rooted forests (each element has at most one upper
cover, roots maximal), n = 4; and ST rank on single-root trees n <= 5."""
import observe as ob
n = 4
FO = [P for P in ob.all_posets(n) if ob.is_forest_rootmax(n, P)]
WK = [Q for Q in ob.all_posets(n) if ob.is_weak(n, Q)]
M = [[ob.ext(n, P, Q) for Q in WK] for P in FO]
for k in ob.kernel(M):
    print("11. steps kernel on forests n=4:", " + ".join(f"({c}){ob.name(n, P)}" for c, P in zip(k, FO) if c != 0))
