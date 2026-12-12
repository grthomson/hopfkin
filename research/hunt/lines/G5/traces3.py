# G5 check (2): three labels, intermediate independence I = {a-b} (c dependent on both), n <= 3
from traces import *
I = {("a", "b"), ("b", "a")}
tot = cons = eq = kk = bad = 0
for n in range(1, 4):
    for P in ps.all_posets(n, "abc"):
        tot += 1
        if phi(P, I) is None: continue
        cons += 1; e = lhs(P, I) == delta_M(phi(P, I), I); k = keyed(P, I)
        eq += e; kk += k; bad += (e != k)
print(f"abc I=a-b: posets {tot}, I-consistent {cons}, linear-equal {eq}, keyed {kk}, keyed!=equal {bad}")
A, B = ps.c_auto()
print("C-auto: phi equal", phi(A, set()) == phi(B, set()), "#Config", sum(ps.delta(A).values()), sum(ps.delta(B).values()), "keyed", keyed(A, set()), keyed(B, set()))
