"""R2: does the class-graded cell polynomial determine the (lo,hi) matrix M_P? (posets n<=4)"""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from g1check import homs, ok3, cls, D, A, P
def inv(Q):
    vec, M = {}, {}
    for f in homs(Q, (D, A, P), ok3):
        k = f.count(A)
        vec[(cls(f), k)] = vec.get((cls(f), k), 0) + 1
        M[(min(f), max(f), k)] = M.get((min(f), max(f), k), 0) + 1
    return tuple(sorted(vec.items())), tuple(sorted(M.items()))
seen = {}
for n in range(1, 5):
    for Q in ps.all_posets(n):
        v, M = inv(Q)
        seen.setdefault(v, set()).add(M)
print("class-vectors with >1 distinct M:", sum(1 for s in seen.values() if len(s) > 1), "of", len(seen))
