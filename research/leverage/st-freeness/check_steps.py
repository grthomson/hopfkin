"""Exhaustive check of the two selection steps in PROOF.md, for marked series-parallel orders, n <= NMAX.

An element is (l, r): l, r = 0 (no mark) or 1 (an original mark); 2 is the fresh mark of Step 2.
l != 0 only on minimal, r != 0 only on maximal elements; originally doubly marked elements are excluded
(PROOF.md, Step 1).
Step 2: T = A || B. Every T' that yields (A*, B*) is T itself, or is disconnected with more relations.
Step 3: T = F ; R, F the first ;-factor. Every connected T' with first factor no larger than F that
        yields (F, R) is T itself, and T yields it exactly once.
"""
import itertools, sys, time
from collections import Counter, defaultdict
from functools import lru_cache
NMAX = int(sys.argv[1])

@lru_cache(None)
def canon(M):
    lab, rel = M
    n = len(lab)
    # invariant classes first, then all permutations inside the classes
    key = [(lab[v], sum(b == v for a, b in rel), sum(a == v for a, b in rel)) for v in range(n)]
    groups = [list(g) for _, g in itertools.groupby(sorted(range(n), key=lambda v: key[v]), key=lambda v: key[v])]
    best = None
    for ps in itertools.product(*[itertools.permutations(g) for g in groups]):
        order = [v for p in ps for v in p]
        pos = {v: i for i, v in enumerate(order)}
        c = (tuple(lab[v] for v in order), tuple(sorted((pos[a], pos[b]) for a, b in rel)))
        if best is None or c < best: best = c
    return best

def join(P, Q, seq):
    n = len(P[0])
    rel = P[1] + tuple((a+n, b+n) for a, b in Q[1])
    if seq: rel += tuple((a, b+n) for a in range(n) for b in range(len(Q[0])))
    return canon((P[0]+Q[0], tuple(sorted(rel))))

def sub(T, S, lab=None):
    S = sorted(S); pos = {v: i for i, v in enumerate(S)}; lab = lab or T[0]
    return canon((tuple(lab[v] for v in S), tuple(sorted((pos[a], pos[b]) for a, b in T[1] if a in pos and b in pos))))

def mins(T): return [v for v in range(len(T[0])) if all(b != v for a, b in T[1])]
def maxs(T): return [v for v in range(len(T[0])) if all(a != v for a, b in T[1])]
def subsets(xs):
    for k in range(len(xs)+1): yield from itertools.combinations(xs, k)
def comps(T):
    left, out = set(range(len(T[0]))), []
    while left:
        c = {left.pop()}; grow = True
        while grow:
            new = {y for a, b in T[1] for x, y in ((a, b), (b, a)) if x in c and y not in c}
            c |= new; grow = bool(new)
        left -= c; out.append(c)
    return out
def downset(T, A): return all(a in A for a, b in T[1] if b in A)
def first_factor(T):
    n = len(T[0]); rel = set(T[1])
    for k in range(1, n):
        for A in itertools.combinations(range(n), k):
            if all((a, b) in rel for a in A for b in range(n) if b not in A): return set(A)
    return set(range(n))

t0 = time.time()
P0 = {1: {(((0, 0),), ())}}
for n in range(2, NMAX+1):
    P0[n] = {join(P, Q, s) for k in range(1, n) for P in P0[k] for Q in P0[n-k] for s in (0, 1)}
print("SP orders", [len(P0[n]) for n in P0])
for n in range(2, NMAX+1):
    MT = set()
    for P in P0[n]:
        mn, mx = mins(P), maxs(P)
        for L in subsets(mn):
            for M in subsets(mx):
                if set(L) & set(M): continue
                MT.add(canon((tuple((int(v in L), int(v in M)) for v in range(n)), P[1])))
    ix2, ix3 = defaultdict(Counter), defaultdict(Counter)
    dis = {T for T in MT if len(comps(T)) > 1}
    ff = {T: len(first_factor(T)) for T in MT if T not in dis}
    for T in MT:
        mn, mx, lab = mins(T), maxs(T), T[0]
        for A in map(set, subsets(range(n))):
            if not A or len(A) == n or not downset(T, A): continue
            B = set(range(n)) - A
            if T not in dis: ix3[sub(T, A), sub(T, B)][T] += 1
            for U in subsets([v for v in mx if v in A and lab[v][1] == 0]):
                for V in subsets([v for v in mn if v in B and lab[v][0] == 0]):
                    l2 = tuple((2 if v in V else l, 2 if v in U else r) for v, (l, r) in enumerate(lab))
                    ix2[sub(T, A, l2), sub(T, B, l2)][T] += 1
    bad2 = bad3 = s2 = other = 0
    for T in dis:
        cs = comps(T)
        for I in subsets(range(len(cs))):
            if not I or len(I) == len(cs): continue
            A = set().union(*[cs[i] for i in I]); B = set(range(n)) - A
            mn, mx, lab = mins(T), maxs(T), T[0]
            l2 = tuple((2 if v in B and v in mn and l == 0 else l, 2 if v in A and v in mx and r == 0 else r)
                       for v, (l, r) in enumerate(lab))
            row = ix2[sub(T, A, l2), sub(T, B, l2)]; s2 += 1
            if row[T] < 1: bad2 += 1
            for T1 in row:
                if T1 != T:
                    other += 1
                    if T1 not in dis or len(T1[1]) <= len(T[1]): bad2 += 1
    for T in ff:
        F = first_factor(T); row = ix3[sub(T, F), sub(T, set(range(n)) - F)]
        if row[T] != 1 or any(T1 != T and ff[T1] <= len(F) for T1 in row): bad3 += 1
    print(f"n={n} marked={len(MT)} disconnected={len(dis)} splits={s2} (other T' met: {other}) step2 failures={bad2}; "
          f"connected={len(ff)} step3 failures={bad3}  ({time.time()-t0:.1f}s)", flush=True)
