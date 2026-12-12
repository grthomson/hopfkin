"""M3-1 set-level shadow of item 2 (in-flight kernel), n <= 5, all k.

Marked poset (R; o): marks o_1..o_k are minimal elements, labelled '0'..'k-1'; others 'z'.
Phi(R;o) is recorded on targets = marked interval orders T (a pointer word with k pre-opened slots
determines T = I_w with slot i marked i; every marked interval order arises). Coefficient =
ext_o(R,T) = #order-preserving, mark-preserving bijections R -> T.
Linear: rank of the matrix = #linear classes. Set level: supp = {T : ext_o(R,T) > 0}.
"""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps


def marked(n):
    out = set()
    for P in ps.all_posets(n):
        mins = [v for v in range(n) if not any(b == v for (_, b) in P[1])]
        for k in range(0, len(mins) + 1):
            for o in itertools.permutations(mins, k):
                lab = ['z'] * n
                for i, v in enumerate(o):
                    lab[v] = str(i)
                out.add(ps.canon(tuple(lab), P[1]))
    return sorted(out)


def ext_m(P, Q):
    n = ps.size(P); q = set(Q[1])
    return sum(1 for phi in itertools.permutations(range(n))
               if all(P[0][i] == Q[0][phi[i]] for i in range(n))
               and all((phi[a], phi[b]) in q for (a, b) in P[1]))


def k_of(P):
    return sum(1 for l in P[0] if l != 'z')


def rank(rows):
    return ps.rank([dict(r) for r in rows])


for n in range(1, 6):
    allm = marked(n)
    byk = defaultdict(list)
    for P in allm:
        byk[k_of(P)].append(P)
    for k in sorted(byk):
        Ps = byk[k]
        Ts = [P for P in Ps if ps.is_interval((('a',) * n, P[1]))]
        rows = [{T: ext_m(P, T) for T in Ts if ext_m(P, T)} for P in Ps]
        lin = rank(rows)
        supps = defaultdict(list)
        for P, r in zip(Ps, rows):
            supps[frozenset(r)].append(P)
        # set-level: are interval-order supports distinct? which non-interval posets collide with an interval order?
        int_supp = {frozenset(rows[Ps.index(T)]): T for T in Ts}
        collide_int = sum(1 for P, r in zip(Ps, rows) if P not in Ts and frozenset(r) in int_supp)
        print(f"n={n} k={k}: marked={len(Ps)} interval={len(Ts)} linear_rank={lin} "
              f"set_classes={len(supps)} intervals_distinct={len(int_supp)==len(Ts)} "
              f"noninterval_with_principal_support={collide_int}/{len(Ps)-len(Ts)}")

# controls
A = ('z',) * 4
two2 = ps.canon(A, ((0, 1), (2, 3)))
Npos = ps.canon(A, ((0, 1), (2, 3), (0, 3)))
both = ps.canon(A, ((0, 1), (2, 3), (0, 3), (2, 1)))
Ts4 = [P for P in marked(4) if k_of(P) == 0 and ps.is_interval((('a',) * 4, P[1]))]
s = lambda P: {T: ext_m(P, T) for T in Ts4 if ext_m(P, T)}
print("C-N/2+2 k=0: supp(2+2)==supp(N):", set(s(two2)) == set(s(Npos)),
      " linear Phi(2+2)==Phi(N):", s(two2) == s(Npos),
      " Phi(2+2) == 2Phi(N)-Phi(2;2 bip):",
      all(s(two2).get(T, 0) == 2 * s(Npos).get(T, 0) - s(both).get(T, 0) for T in Ts4))
