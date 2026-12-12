"""S2 checks 5-7 (see runs.py docstring)."""
from collections import Counter
from itertools import permutations, product
import observe as ob
import runs as rn

def steps(n, rel):
    """all step sequences (ordered partitions into antichains of minimal elements)."""
    s = set(rel)
    out = []
    def go(done, seq):
        if len(done) == n:
            out.append(tuple(seq)); return
        en = [x for x in range(n) if x not in done and all(y in done for y in range(n) if (y, x) in s)]
        for m in range(1, 1 << len(en)):
            A = frozenset(en[i] for i in range(len(en)) if m >> i & 1)
            go(done | A, seq + [A])
    go(frozenset(), [])
    return out

def cauto():
    P1 = [(0, 1), (2, 3), (4, 5)]
    P2 = [(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)]
    for nm, P in [("(a;a)||(a;a)||(a;a)", P1), ("(a;a)||((a||a);(a||a))", P2)]:
        L = rn.runs(6, P)
        S = steps(6, P)
        types = Counter(tuple(len(A) for A in seq) for seq in S)
        lin = types[(1,) * 6]
        print(f"5. {nm}: #ST runs {len(L)}, distinct pointer words {len(set(L))}, "
              f"#linear ext {lin}, step types {dict(sorted(types.items()))}")
    L1, L2 = Counter(rn.runs(6, P1)), Counter(rn.runs(6, P2))
    T1 = Counter(tuple(len(A) for A in q) for q in steps(6, P1))
    T2 = Counter(tuple(len(A) for A in q) for q in steps(6, P2))
    print(f"   step-type sets equal: {set(T1) == set(T2)}; step multisets equal: {T1 == T2}")
    print(f"   ST word sets equal: {set(L1) == set(L2)}; ST multisets equal: {L1 == L2}")
    only1 = set(L1) - set(L2); only2 = set(L2) - set(L1)
    print(f"   ST words only in first: {len(only1)}, only in second: {len(only2)}")

def lab_canon(n, rel, lab):
    best = None
    for p in permutations(range(n)):
        inv = [0] * n
        for i, x in enumerate(p):
            inv[x] = i
        key = (tuple(lab[p[i]] for i in range(n)), tuple(sorted((inv[a], inv[b]) for (a, b) in rel)))
        if best is None or key < best:
            best = key
    return best

def lab_ext(n, P, Q):
    (lp, rp), (lq, rq) = P, Q
    q = set(rq)
    c = 0
    for phi in permutations(range(n)):
        if all(lp[x] == lq[phi[x]] for x in range(n)) and all((phi[a], phi[b]) in q for (a, b) in rp):
            c += 1
    return c

def labelled(n, k=2):
    seen = set()
    for P in ob.all_posets(n):
        for lab in product(range(k), repeat=n):
            seen.add(lab_canon(n, P, lab))
    return sorted(seen)

def two_labels():
    for n in range(1, 5):
        Ls = labelled(n)
        SP = [x for x in Ls if ob.is_sp(n, list(x[1]))]
        INT = [x for x in Ls if ob.is_interval(n, list(x[1]))]
        Mx = [[lab_ext(n, P, Q) for Q in INT] for P in SP]
        rk = ob.rank(Mx)
        Mall = [[lab_ext(n, P, Q) for Q in INT] for P in Ls]
        rka = ob.rank(Mall)
        print(f"6. two labels n={n}: labelled posets {len(Ls)}, SP {len(SP)}, interval {len(INT)}; "
              f"ST rank on SP {rk} {'INJECTIVE' if rk == len(SP) else 'not injective'}; on all {rka}")

def relations_span():
    for n in (4, 5):
        Ps = ob.all_posets(n)
        idx = {P: i for i, P in enumerate(Ps)}
        INT = [P for P in Ps if ob.is_interval(n, P)]
        rels = []
        for P in Ps:
            s = set(P)
            for a, b, c, d in permutations(range(n), 4):
                if (a, b) in s and (c, d) in s and all((x, y) not in s and (y, x) not in s
                        for x, y in [(a, c), (a, d), (b, c), (b, d)]):
                    v = [0] * len(Ps)
                    for add, coef in [([], 1), ([(a, d)], -1), ([(c, b)], -1), ([(a, d), (c, b)], 1)]:
                        Q = ob.canon(n, sorted(rn.closure(n, list(P) + add)))
                        v[idx[Q]] += coef
                    rels.append(v)
        Mx = [[ob.ext(n, P, Q) for Q in INT] for P in Ps]
        kdim = len(Ps) - ob.rank(Mx)
        # every relation in kernel?
        inker = all(all(sum(v[i] * Mx[i][j] for i in range(len(Ps))) == 0 for j in range(len(INT))) for v in rels)
        rdim = ob.rank(rels)
        print(f"7. n={n}: ker dim {kdim}; 2+2 relations: {len(rels)} instances, all in kernel {inker}, span dim {rdim}")

if __name__ == "__main__":
    relations_span()
    two_labels()
    cauto()
