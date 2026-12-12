import sys; sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
P4 = ps.all_posets(4)
def show(P): return "{" + ",".join(f"{a}<{b}" for a,b in P[1]) + "}"
for name, C in [("SP", ps.is_sp), ("interval", ps.is_interval)]:
    Cn = [Q for Q in P4 if C(Q)]
    for v in ps.nullspace(P4, lambda P: {Q: ps.ext(P, Q) for Q in Cn}):
        print(name, " + ".join(f"{c}*{show(P)}" for P, c in v.items()))
