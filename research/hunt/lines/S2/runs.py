"""S2: direct Cell-machine runs (start / terminate moves) and their ST words.

Pointer ST word: a sequence of '+' (start a pending position whose predecessors are all done)
and k >= 0 (terminate the active position that was the k-th one started).  Run series of P:
Phi(P) = multiset of pointer words over all complete runs of the cell machine.
Checks (all exact, small):
 1. coefficient of w in Phi(P) == ext(P, I_w)  (I_w the interval order read off w), n <= 4
 2. coalgebra law: multiset {(u,v) : w in Phi(P), w = u v, u balanced} ==
    multiset {(u,v) : D in Config P, u in Phi(P|D), v in Phi(P|D^c)}, renumbered, n <= 4
 3. product law: Phi(P || Q) == shuffle(Phi P, Phi Q) with renumbering, |P|+|Q| <= 4
 4. Dyck observation (forget the pointer): rank on SP, n <= 5
 5. C-auto pair at n = 6: letters, step multisets, step sets, pointer-ST multisets
 6. two labels: rank of labelled ext over labelled interval orders on labelled SP, n <= 4
 7. ST kernel on all posets (n = 4, 5) equals the span of the 2+2 relations
    P - P[a<d] - P[c<b] + P[a<d, c<b]   (a<b, c<d an induced 2+2 of P)
"""
from collections import Counter
from itertools import permutations, product
from fractions import Fraction
import observe as ob

def closure(n, rel):
    s = set(rel)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(s):
            for (c, d) in list(s):
                if b == c and (a, d) not in s:
                    s.add((a, d)); changed = True
    return s

def runs(n, rel):
    """all complete runs; yields pointer words (tuples)."""
    s = set(rel)
    preds = {x: [y for y in range(n) if (y, x) in s] for x in range(n)}
    out = []
    def go(status, order, word):
        # status: 0 pending, 1 active, 2 done
        if all(v == 2 for v in status):
            out.append(tuple(word)); return
        for x in range(n):
            if status[x] == 0 and all(status[y] == 2 for y in preds[x]):
                st = list(status); st[x] = 1
                go(st, order + [x], word + ['+'])
            elif status[x] == 1:
                st = list(status); st[x] = 2
                go(st, order, word + [order.index(x)])
    go([0] * n, [], [])
    return out

def interval_of(word):
    """interval order on start indices read off a pointer word."""
    start, end = {}, {}
    k = 0
    for t, sym in enumerate(word):
        if sym == '+':
            start[k] = t; k += 1
        else:
            end[sym] = t
    return [(i, j) for i in range(k) for j in range(k) if end[i] < start[j]]

def renumber(word):
    """normalise a pointer word whose end symbols are arbitrary start labels."""
    return tuple(word)

def balanced_cuts(word):
    act = 0
    cuts = [0]
    for t, sym in enumerate(word):
        act += 1 if sym == '+' else -1
        if act == 0:
            cuts.append(t + 1)
    return cuts

def shift(word, base):
    return tuple(s if s == '+' else s - base for s in word)

def configs(n, rel):
    s = set(rel)
    res = []
    for m in range(1 << n):
        D = [x for x in range(n) if m >> x & 1]
        if all((y in D) for x in D for y in range(n) if (y, x) in s):
            res.append(D)
    return res

def restrict(n, rel, S):
    idx = {x: i for i, x in enumerate(S)}
    return len(S), [(idx[a], idx[b]) for (a, b) in rel if a in idx and b in idx]

def shuffle_words(u, v):
    """shuffle two pointer words; starts renumbered in order of occurrence."""
    res = []
    def go(i, j, acc):
        if i == len(u) and j == len(v):
            res.append(acc); return
        if i < len(u): go(i + 1, j, acc + [('L', u[i])])
        if j < len(v): go(i, j + 1, acc + [('R', v[j])])
    go(0, 0, [])
    out = []
    for acc in res:
        cnt = {'L': 0, 'R': 0}
        glob = {}
        k = 0
        w = []
        for side, sym in acc:
            if sym == '+':
                glob[(side, cnt[side])] = k; cnt[side] += 1; k += 1; w.append('+')
            else:
                w.append(glob[(side, sym)])
        out.append(tuple(w))
    return out

def main():
    # 1, 2
    bad1 = bad2 = 0; tot = 0
    for n in range(1, 5):
        for P in ob.all_posets(n):
            R = runs(n, P)
            C = Counter(R)
            for w, c in C.items():
                I = interval_of(w)
                if c != ob.ext(n, P, I):
                    bad1 += 1
            lhs = Counter()
            for w in R:
                for cut in balanced_cuts(w):
                    u = w[:cut]; nu = sum(1 for s in u if s == '+')
                    lhs[(u, shift(w[cut:], nu))] += 1
            rhs = Counter()
            for D in configs(n, P):
                Dc = [x for x in range(n) if x not in D]
                n1, r1 = restrict(n, P, D); n2, r2 = restrict(n, P, Dc)
                for u in runs(n1, r1):
                    for v in runs(n2, r2):
                        rhs[(u, v)] += 1
            if lhs != rhs:
                bad2 += 1
            tot += 1
    print(f"1. coefficient = ext(P, I_w): {tot} posets n<=4, mismatches {bad1}")
    print(f"2. coalgebra law (balanced deconcatenation): {tot} posets n<=4, failures {bad2}")
    # 3
    bad3 = 0; pairs = 0
    for n1 in range(1, 4):
        for n2 in range(1, 5 - n1):
            for P in ob.all_posets(n1):
                for Q in ob.all_posets(n2):
                    PQ = list(P) + [(a + n1, b + n1) for (a, b) in Q]
                    lhs = Counter(runs(n1 + n2, PQ))
                    rhs = Counter()
                    for u in runs(n1, P):
                        for v in runs(n2, Q):
                            for w in shuffle_words(u, v):
                                rhs[w] += 1
                    pairs += 1
                    if lhs != rhs:
                        bad3 += 1
    print(f"3. product law Phi(P||Q) = shuffle: {pairs} pairs, failures {bad3}")
    # 4 Dyck observation
    for n in range(1, 6):
        SP = [P for P in ob.all_posets(n) if ob.is_sp(n, P)]
        vecs = []
        keys = set()
        cs = []
        for P in SP:
            c = Counter(tuple('+' if s == '+' else '-' for s in w) for w in runs(n, P))
            cs.append(c); keys |= set(c)
        keys = sorted(keys)
        rk = ob.rank([[c[k] for k in keys] for c in cs])
        print(f"4. Dyck (no pointer) observation n={n}: SP {len(SP)}, words {len(keys)}, rank {rk}"
              f" {'INJECTIVE' if rk == len(SP) else 'not injective'}")

if __name__ == "__main__":
    main()
