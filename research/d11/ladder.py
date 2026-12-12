"""Δ11 B: exact kernel checks for the ladder (unlabelled posets, sizes ≤ N).

B1: is ker(SF) = R_{2+2}+R_{3+1} (= K_semiorders, M1 1.4.1)?  SF = start/finish logs, no pointers.
B2: C_k = interval orders of width ≤ k. Check the M1 bi-ideal criteria (hereditary, ;-closed) and the
    bi-ideal property directly, give dim K_{C_k}, and compare K_{C_k} with the kernel of pointer-ST
    logs of runs with at most k events active at once (k workers).
Kernel equality test: ker A = ker B (as maps out of V_n) iff rank A = rank B = rank [A | B].
"""
import sys, time, itertools
from collections import defaultdict
from functools import lru_cache
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

THREE_ONE = [(0, 1), (1, 2), (0, 2)]  # chain 0<1<2, element 3 isolated


def is_semi(P):
    return ps.is_interval(P) and (ps.size(P) < 4 or not ps._has_induced(P, 4, THREE_ONE))


def width(P):
    n, s = ps.size(P), set(P[1])
    w = 0
    for r in range(1, n + 1):
        for sub in itertools.combinations(range(n), r):
            if all((a, b) not in s and (b, a) not in s for a, b in itertools.combinations(sub, 2)):
                w = r
    return w


def run_words(P, kind, cap=None):
    """dict word -> #runs. kind 'sf': start/finish letters; 'pst': '+' / index of the finishing
    event among the active ones (in start order). cap: at most `cap` active at once."""
    n, s = ps.size(P), set(P[1])
    preds = [frozenset(a for a in range(n) if (a, b) in s) for b in range(n)]

    @lru_cache(maxsize=None)
    def go(done, active):
        if len(done) == n:
            return {(): 1}
        out = {}
        def add(letter, sub):
            for w, c in sub.items():
                k = (letter,) + w
                out[k] = out.get(k, 0) + c
        if cap is None or len(active) < cap:
            for x in range(n):
                if x not in done and x not in active and preds[x] <= done:
                    add('s' if kind in ('sf', 'fifo') else '+', go(done, active + (x,)))
        for i, x in enumerate(active):
            if kind == 'fifo' and i > 0:
                break
            add('f' if kind in ('sf', 'fifo') else str(i), go(done | {x}, active[:i] + active[i + 1:]))
        return out
    return go(frozenset(), ())


def ext_row(P, C):
    return {Q: ps.ext(P, Q) for Q in C}


def same_kernel(Ps, f, g):
    A = [f(P) for P in Ps]
    B = [g(P) for P in Ps]
    AB = [{('A', k): v for k, v in a.items()} | {('B', k): v for k, v in b.items()} for a, b in zip(A, B)]
    ra, rb, rab = ps.rank(A), ps.rank(B), ps.rank(AB)
    return len(Ps) - ra, len(Ps) - rb, ra == rb == rab


def b1(N):
    print("B1: ker SF vs R_{2+2}+R_{3+1} (= K_semiorders)")
    for n in range(1, N + 1):
        t = time.time()
        Ps = ps.all_posets(n)
        semi = [Q for Q in Ps if is_semi(Q)]
        sf = {P: run_words(P, 'sf') for P in Ps}
        dsf, dsemi, eq = same_kernel(Ps, sf.get, lambda P: ext_row(P, semi))
        inter = len(Ps) - ps.rank([{('A', k): v for k, v in sf[P].items()} |
                                   {('B', k): v for k, v in ext_row(P, semi).items()} for P in Ps])
        intv = [Q for Q in Ps if ps.is_interval(Q)]
        _, dint, _ = same_kernel(Ps, sf.get, lambda P: ext_row(P, intv))
        both = len(Ps) - ps.rank([{('A', k): v for k, v in sf[P].items()} |
                                  {('B', k): v for k, v in ext_row(P, intv).items()} for P in Ps])
        print(f"  n={n}: #posets {len(Ps)}, #semiorders {len(semi)}, dim ker SF {dsf}, "
              f"dim K_semi {dsemi}, dim(ker SF ∩ K_semi) {inter}, equal: {eq}; "
              f"R_2+2 ⊆ ker SF: {both == dint} ({both}/{dint})  ({time.time() - t:.1f}s)")


def b2(N, ks=(1, 2, 3)):
    print("B2: C_k = interval orders of width <= k")
    allP = {n: ps.all_posets(n) for n in range(N + 1)}
    for k in ks:
        C = {n: [Q for Q in allP[n] if ps.is_interval(Q) and width(Q) <= k] for n in allP}
        inC = {Q for n in C for Q in C[n]}
        # M1 criteria: hereditary and ;-closed (within sizes ≤ N)
        her = all(ps.restrict(Q, sub) in inC for Q in inC
                  for r in range(ps.size(Q)) for sub in itertools.combinations(range(ps.size(Q)), r))
        seqc = all(ps.seq(Q1, Q2) in inC for Q1 in inC for Q2 in inC if ps.size(Q1) + ps.size(Q2) <= N)
        dims, eqs = [], []
        for n in range(1, N + 1):
            d, _, eq = same_kernel(allP[n], lambda P: ext_row(P, C[n]),
                                   lambda P: run_words(P, 'pst', cap=k))
            dims.append(d); eqs.append(eq)
        # direct bi-ideal check: K ∥ V ⊆ K and Δ K ⊆ K⊗V + V⊗K, via kernel bases
        ok_ideal = ok_coideal = True
        K = {n: ps.nullspace(allP[n], lambda P, n=n: ext_row(P, C[n])) for n in range(1, N + 1)}
        for n in K:
            for x in K[n]:
                for m in range(0, N - n + 1):
                    for y in allP[m]:
                        z = ps.parv(x, {y: 1})
                        if any(sum(c * ps.ext(P, Q) for P, c in z.items()) for Q in C[n + m]):
                            ok_ideal = False
                dx = ps.lin(ps.delta, x)
                for Q1 in inC:
                    for Q2 in inC:
                        if sum(c * ps.ext(P1, Q1) * ps.ext(P2, Q2) for (P1, P2), c in dx.items()
                               if ps.size(P1) == ps.size(Q1) and ps.size(P2) == ps.size(Q2)):
                            ok_coideal = False
        print(f"  k={k}: #C_n {[len(C[n]) for n in range(1, N + 1)]}, dim K {dims}, hereditary {her}, "
              f";-closed {seqc}, ∥-ideal {ok_ideal}, Δ-coideal {ok_coideal}, "
              f"K = ker(pointer-ST, ≤{k} active) {all(eqs)}")


def add_rels(P, rels):
    """P with the relations added (on P's own element numbering), canonicalised"""
    return ps.mk(P[0], tuple(P[1]) + tuple(rels))


def rel22(P):
    """the embedded 2+2 relations of P: P - P[a<d] - P[c<b] + P[a<d, c<b]"""
    n, s = ps.size(P), set(P[1])
    out = []
    for a, b, c, d in itertools.permutations(range(n), 4):
        if (a, b) in s and (c, d) in s and all((x, y) not in s and (y, x) not in s
                                               for x, y in [(a, c), (a, d), (b, c), (b, d)]):
            out.append(ps.vadd(ps.vadd(ps.vadd({P: 1}, {add_rels(P, [(a, d)]): 1}, -1),
                                       {add_rels(P, [(c, b)]): 1}, -1), {add_rels(P, [(a, d), (c, b)]): 1}))
    return out


def labelled_orders(m):
    """all strict orders on 0..m-1 (labelled), as frozensets of pairs"""
    pairs = [(i, j) for i in range(m) for j in range(m) if i != j]
    seen = set()
    for r in range(len(pairs) + 1):
        for sub in itertools.combinations(pairs, r):
            t = frozenset(ps.tclose(m, sub))
            if all((j, i) not in t for (i, j) in t) and t not in seen:
                seen.add(t)
                yield t


def expansion(k, Ck):
    """A_{k+1} = sum c_Q Q modulo K_{C_k}, Q over width ≤ k (interval) orders on k+1 points:
    returns {labelled order on 0..k: coefficient}, spread evenly over labelled copies"""
    m = k + 1
    A = ps.antichain(m)
    targets = Ck[m]
    keys = [A] + targets
    ker = ps.nullspace(keys, lambda P: ext_row(P, targets))
    v = [x for x in ker if x.get(A)]
    assert len(v) == 1
    v = {Q: -c / v[0][A] for Q, c in v[0].items() if Q != A}   # A = sum v_Q Q
    lab = defaultdict(list)
    for t in labelled_orders(m):
        lab[ps.mk('a' * m, tuple(t))].append(t)
    return {t: c / len(lab[Q]) for Q, c in v.items() for t in lab[Q]}, v


def rel_exp(P, k, exp):
    """embedded expansion relations: P - sum c_t P[t on S] for each antichain S of size k+1"""
    n, s = ps.size(P), set(P[1])
    out = []
    for S in itertools.permutations(range(n), k + 1):
        if S != tuple(sorted(S)):
            continue
        if any((x, y) in s for x in S for y in S):
            continue
        v = {P: 1}
        for t, c in exp.items():
            v = ps.vadd(v, {add_rels(P, [(S[i], S[j]) for (i, j) in t]): 1}, -c)
        out.append(v)
    return out


def a2(N, ks=(1, 2, 3)):
    print("2a: generators of the width <= k kernel")
    allP = {n: ps.all_posets(n) for n in range(N + 1)}
    for k in ks:
        C = {n: [Q for Q in allP[n] if ps.is_interval(Q) and width(Q) <= k] for n in allP}
        exp, v = expansion(k, C)
        print(f"  k={k}: A_{k + 1} = " + " + ".join(f"{c}*{Q[1]}" for Q, c in v.items()))
        for n in range(1, N + 1):
            R22 = [r for P in allP[n] for r in rel22(P)]
            RE = [r for P in allP[n] for r in rel_exp(P, k, exp)]
            inK = all(sum(c * ps.ext(P, Q) for P, c in r.items()) == 0 for r in R22 + RE for Q in C[n])
            dimK = len(allP[n]) - len(C[n])
            print(f"    n={n}: dim K {dimK}, rank(2+2) {ps.rank(R22)}, rank(exp) {ps.rank(RE)}, "
                  f"rank(both) {ps.rank(R22 + RE)}, all in K {inK}")


def b2b(N):
    print("2b: ker SF (no pointers): ∥-ideal? Δ-coideal?")
    allP = {n: ps.all_posets(n) for n in range(N + 1)}
    sf = {P: run_words(P, 'sf') for n in allP for P in allP[n]}
    SF = lambda v: ps.lin(lambda P: sf[P] if P in sf else run_words(P, 'sf'), v)
    for n in range(1, N + 1):
        K = ps.nullspace(allP[n], sf.get)
        bad_i = bad_c = None
        for x in K:
            for m in range(0, N - n + 1):
                for y in allP[m]:
                    if bad_i is None and SF(ps.parv(x, {y: 1})):
                        bad_i = (x, y)
            dx = ps.lin(ps.delta, x)
            img = {}
            for (P1, P2), c in dx.items():
                for w1, c1 in sf[P1].items():
                    for w2, c2 in sf[P2].items():
                        img = ps.vadd(img, {(w1, w2): c * c1 * c2})
            if bad_c is None and img:
                bad_c = x
        print(f"  n={n}: dim ker {len(K)}, ideal {bad_i is None}, coideal {bad_c is None}"
              + (f", ideal witness {bad_i}" if bad_i else "") + (f", coideal witness {bad_c}" if bad_c else ""))


def c2c(N):
    print("2c: start/finish logs restricted to FIFO completions vs the semiorder rung")
    for n in range(1, N + 1):
        Ps = ps.all_posets(n)
        semi = [Q for Q in Ps if is_semi(Q)]
        d1, d2, eq = same_kernel(Ps, lambda P: run_words(P, 'fifo'), lambda P: ext_row(P, semi))
        print(f"  n={n}: dim ker SF_FIFO {d1}, dim K_semi {d2}, equal {eq}")


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    which = sys.argv[2] if len(sys.argv) > 2 else "b1b2"
    if "b1" in which: b1(N)
    if "b2" in which: b2(N)
    if "a2" in which: a2(N)
    if "2b" in which: b2b(N)
    if "2c" in which: c2c(N)
