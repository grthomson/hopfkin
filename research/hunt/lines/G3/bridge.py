# G3 check: in-flight pairs (grouping ~, any downset D) factor as saturated (D,~1,~2) + bridge regrouping.
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def lt(P):
    return set(P[1])

def partitions(s):
    s = list(s)
    if not s: yield []; return
    x, rest = s[0], s[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [p[i] | {x}] + p[i+1:]
        yield p + [frozenset({x})]

def connected(R, K):
    K = set(K); seen = {next(iter(K))}; st = list(seen)
    while st:
        v = st.pop()
        for (a, b) in R:
            for (u, w) in ((a, b), (b, a)):
                if u == v and w in K and w not in seen:
                    seen.add(w); st.append(w)
    return seen == K

def acyclic(R, part):
    cls = {v: i for i, K in enumerate(part) for v in K}
    E = {(cls[a], cls[b]) for (a, b) in R if cls[a] != cls[b]}
    n = len(part); reach = set(E); ch = True
    while ch:
        ch = False
        for (a, b) in list(reach):
            for (c, d) in E:
                if b == c and (a, d) not in reach: reach.add((a, d)); ch = True
    return all((i, i) not in reach for i in range(n))

def adm(R, V):
    return [p for p in partitions(V) if all(connected(R, K) for K in p) and acyclic(R, p)]

def comps(R, K):
    K = set(K); out = []
    while K:
        v = next(iter(K)); C = {v}; st = [v]
        while st:
            u = st.pop()
            for (a, b) in R:
                for (x, y) in ((a, b), (b, a)):
                    if x == u and y in K and y not in C: C.add(y); st.append(y)
        out.append(frozenset(C)); K -= C
    return out

bad = 0; tot = 0
for n in range(0, 6):
    for P in ps.all_posets(n):
        R = lt(P); V = range(n)
        A = adm(R, V); Ds = ps.downsets(P)
        # LHS: all (~, D); image (D, ~1, ~2) via components
        from collections import Counter
        img = Counter()
        for p in A:
            for D in Ds:
                s1 = frozenset(c for K in p for c in comps(R, set(K) & D) if c)
                s2 = frozenset(c for K in p for c in comps(R, set(K) - D) if c)
                img[(D, s1, s2)] += 1
        # RHS: (D, ~1 adm on P|D, ~2 adm on P|Dc), fibre = bridges of Q0
        for D in Ds:
            RD = {(a, b) for (a, b) in R if a in D and b in D}
            RU = {(a, b) for (a, b) in R if a not in D and b not in D}
            for p1 in adm(RD, sorted(D)):
                for p2 in adm(RU, sorted(set(V) - D)):
                    base = p1 + p2
                    # bridges: admissible coarsenings whose classes meet each side in pairwise Q0-incomparable sub-classes
                    cnt = 0
                    for q in adm(R, V):
                        if not all(any(K <= Q for Q in q) for K in base): continue
                        ok = all(set(comps(R, set(Q) & D)) == set(K for K in p1 if K <= Q) and
                                 set(comps(R, set(Q) - D)) == set(K for K in p2 if K <= Q) for Q in q)
                        cnt += ok
                    tot += 1
                    if img[(D, frozenset(p1), frozenset(p2))] != cnt or cnt < 1: bad += 1
print("triples", tot, "mismatches", bad)
# witness: same tensor triple (.,.,.||.), different in-flight counts
for name, P in (("C2", ps.chain(2)), ("anti2", ps.antichain(2))):
    R = lt(P); print(name, "pairs (~,D) over D={min}:", sum(1 for p in adm(R, range(2)) for D in ps.downsets(P) if D == frozenset({0})))
