"""Set-level (Boolean) shadow checks for S2S8. Imports the shared toolkit; no new poset toolkit.

Part I semantics (letters = basis of V, words = T(V)):
  Log : words of linearisations                          letter = label
  St  : step sequences                                    letter = label multiset of a step
  SF  : start/finish logs WITHOUT slot pointers           letter = prime balanced block
Part II: pointer ST words of Cell-machine runs ('+' per start, k = terminate k-th started slot).
Boolean shadow: Phi_set(P) = supp Phi(P) (sets, union, no multiplicity, no subtraction).
"""
import sys, itertools
from collections import Counter
from functools import lru_cache
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

# ------------------------------------------------------------------ run enumeration (multisets)

def preds(P):
    n = ps.size(P)
    return [frozenset(a for (a, b) in P[1] if b == v) for v in range(n)]


@lru_cache(maxsize=None)
def LOG(P):
    """Counter of words (tuples of letters)"""
    return Counter({w: c for w, c in ps.linear_extensions(P).items()})


@lru_cache(maxsize=None)
def ST_steps(P):
    n = ps.size(P); pr = preds(P); out = Counter()
    def go(done, word):
        if len(done) == n:
            out[tuple(word)] += 1; return
        mins = [v for v in range(n) if v not in done and pr[v] <= done]
        for r in range(1, len(mins) + 1):
            for S in itertools.combinations(mins, r):
                go(done | set(S), word + [tuple(sorted(P[0][v] for v in S))])
    go(frozenset(), [])
    return out


@lru_cache(maxsize=None)
def SF_flat(P):
    """Counter of pointerless start/finish traces (flat token tuples)"""
    n = ps.size(P); pr = preds(P); out = Counter()
    def go(done, active, word):
        if len(done) == n:
            out[tuple(word)] += 1; return
        for v in range(n):
            if v not in done and v not in active and pr[v] <= done:
                go(done, active | {v}, word + [('s', P[0][v])])
        for v in active:
            go(done | {v}, active - {v}, word + [('f', P[0][v])])
    go(frozenset(), frozenset(), [])
    return out


def sf_blocks(t):
    """factor a flat SF trace into prime balanced blocks"""
    out, cur, bal = [], [], 0
    for x in t:
        cur.append(x); bal += 1 if x[0] == 's' else -1
        if bal == 0:
            out.append(tuple(cur)); cur = []
    return tuple(out)


@lru_cache(maxsize=None)
def SF(P):
    return Counter({sf_blocks(t): c for t, c in SF_flat(P).items()})


@lru_cache(maxsize=None)
def PST(P):
    """pointer ST words; '+' carries the label (one label -> plain '+')"""
    n = ps.size(P); pr = preds(P); out = Counter()
    def go(done, active, k, word):   # active: tuple of (slot, v)
        if len(done) == n:
            out[tuple(word)] += 1; return
        for v in range(n):
            if v not in done and all(v != a for (_, a) in active) and pr[v] <= done:
                go(done, active + ((k, v),), k + 1, word + [('+', P[0][v])])
        for i, (s, v) in enumerate(active):
            go(done | {v}, active[:i] + active[i + 1:], k, word + [s])
    go(frozenset(), (), 0, [])
    return out


SEMS = {"Log": LOG, "St": ST_steps, "SF": SF}

# ------------------------------------------------------------------ helpers

def phi_set(F, P):
    return frozenset(F(P))


def nfactors(P):
    n = ps.size(P); k = 0; rels = set(P[1]); cur = 0
    # count ordinal factors: number of nontrivial cut downsets + 1
    cuts = [D for D in ps.downsets(P) if 0 < len(D) < n and all((a, b) in rels for a in D for b in set(range(n)) - D)]
    return len(cuts) + 1


def chains_irred(P):
    """chains of downsets with ;-irreducible gaps, as tuples of gap posets"""
    n = ps.size(P); full = frozenset(range(n)); res = []
    Ds = ps.downsets(P)
    def go(D, acc):
        if D == full:
            res.append(tuple(acc)); return
        for E in Ds:
            if D < E:
                g = ps.restrict(P, E - D)
                if ps.seq_irreducible(g):
                    go(E, acc + [g])
    go(frozenset(), [])
    return res


def check_partI(posets):
    """(1) set level: seq law, split law, reconstruction from phi1 over chains"""
    bad = Counter()
    for name, F in SEMS.items():
        for P in posets:
            W = phi_set(F, P)
            # counit: no empty word for nonempty P
            if ps.size(P) and () in W: bad[name, 'counit'] += 1
            # split law: {(u,v): uv in W} == U_D F(P|D) x F(P|D^c)
            lhs = {(w[:i], w[i:]) for w in W for i in range(len(w) + 1)}
            rhs = set()
            for (a, b) in ps.delta(P):
                rhs |= {(u, v) for u in phi_set(F, a) for v in phi_set(F, b)}
            if lhs != rhs: bad[name, 'split'] += 1
            # reconstruction: W == U_chains phi1(g1)...phi1(gk)
            rec = set()
            for ch in chains_irred(P):
                letters = [[w for w in phi_set(F, g) if len(w) == 1] for g in ch]
                for pick in itertools.product(*letters):
                    rec.add(tuple(x[0] for x in pick))
            if ps.size(P) == 0: rec = {()}
            if rec != W: bad[name, 'reconstruct'] += 1
    return bad


def check_seq(posets, maxn):
    bad = Counter()
    for P in posets:
        for Q in posets:
            if ps.size(P) + ps.size(Q) > maxn or not ps.size(P) or not ps.size(Q):
                continue
            for name, F in SEMS.items():
                lhs = phi_set(F, ps.seq(P, Q))
                rhs = {u + v for u in phi_set(F, P) for v in phi_set(F, Q)}
                if lhs != rhs: bad[name] += 1
    return bad


def collisions(F, posets):
    """singleton pairs with equal Phi_set; split by: linear equal? factor counts differ?"""
    by = {}
    for P in posets:
        by.setdefault((ps.size(P), phi_set(F, P)), []).append(P)
    pairs = [(P, Q) for cls in by.values() for P, Q in itertools.combinations(cls, 2)]
    lin_diff = sum(1 for P, Q in pairs if F(P) != F(Q))
    fac_diff = sum(1 for P, Q in pairs if nfactors(P) != nfactors(Q))
    return len(pairs), lin_diff, fac_diff, pairs

# ------------------------------------------------------------------ Part II helpers

def shuffle_ptr(u, v):
    out = set()
    def go(i, j, mu, mv, k, acc):
        if i == len(u) and j == len(v):
            out.add(tuple(acc)); return
        if i < len(u):
            x = u[i]
            if isinstance(x, tuple):
                go(i + 1, j, mu + [k], mv, k + 1, acc + [x])
            else:
                go(i + 1, j, mu, mv, k, acc + [mu[x]])
        if j < len(v):
            x = v[j]
            if isinstance(x, tuple):
                go(i, j + 1, mu, mv + [k], k + 1, acc + [x])
            else:
                go(i, j + 1, mu, mv, k, acc + [mv[x]])
    go(0, 0, [], [], 0, [])
    return out


def bal_splits(w):
    out = set(); opened = 0; closed = 0
    for i in range(len(w) + 1):
        if opened == closed:
            u, v = w[:i], w[i:]
            v2 = tuple(x if isinstance(x, tuple) else x - opened for x in v)
            out.add((u, v2))
        if i < len(w):
            if isinstance(w[i], tuple): opened += 1
            else: closed += 1
    return out


def interval_of(w):
    starts, ends, k = {}, {}, 0
    for t, x in enumerate(w):
        if isinstance(x, tuple): starts[k] = t; k += 1
        else: ends[x] = t
    rel = [(i, j) for i in range(k) for j in range(k) if ends[i] < starts[j]]
    return ps.mk('a' * k, rel)


def find_22(P):
    n = ps.size(P); s = set(P[1]); out = []
    for a, b, c, d in itertools.permutations(range(n), 4):
        if (a, b) in s and (c, d) in s and not any(x in s for x in [(a, c), (c, a), (a, d), (d, a), (b, c), (c, b), (b, d), (d, b)]):
            out.append((a, b, c, d))
    return out


def add_rel(P, extra):
    return ps.mk(P[0], list(P[1]) + extra)


def main():
    one = [P for n in range(6) for P in ps.all_posets(n)]
    two = [P for n in range(5) for P in ps.all_posets(n, "ab")]
    print("== Part I ==")
    print("(1) Boolean checkpoint-semantics laws + reconstruction, one label n<=5:", dict(check_partI(one)) or "all hold")
    print("(1) same, labels {a,b} n<=4:", dict(check_partI(two)) or "all hold")
    print("    ; -> concatenation, one label |P|+|Q|<=5:", dict(check_seq(one, 5)) or "all hold")
    print("    ; -> concatenation, labels {a,b} |P|+|Q|<=4:", dict(check_seq(two, 4)) or "all hold")
    # C-shadow pair
    x = ps.mk("aab", [(1, 2)]); y = ps.seq(ps.mk("a"), ps.mk("ab"))
    print("C-shadow pair a||(a;b) vs a;(a||b): Log_set equal:", phi_set(LOG, x) == phi_set(LOG, y),
          "| Log multisets:", dict(LOG(x)), dict(LOG(y)), "| factors:", nfactors(x), nfactors(y))
    aa, ca = ps.antichain(2), ps.chain(2)
    print("a||a vs a;a: Log_set equal:", phi_set(LOG, aa) == phi_set(LOG, ca), "| Log:", dict(LOG(aa)), dict(LOG(ca)))
    for name, F in SEMS.items():
        for lab, pool in (("one label n<=5", one), ("labels {a,b} n<=4", two)):
            npairs, lind, facd, _ = collisions(F, pool)
            print(f"  {name} {lab}: Phi_set-equal singleton pairs {npairs}; linear-unequal {lind}; factor-count-differing {facd}")
    # per-size first collisions for SF (one label)
    for n in range(2, 6):
        pool = ps.all_posets(n)
        _, _, _, pairs = collisions(SF, pool)
        lin_pairs = sum(1 for P, Q in itertools.combinations(pool, 2) if SF(P) == SF(Q))
        print(f"  SF one label n={n}: set-level equal pairs {len(pairs)}, linear-equal pairs {lin_pairs}")
        if n == 4:
            for P, Q in pairs: print("     ", P, Q)
    # St absorption: {a||b} vs {a||b, a;b}
    ab = ps.mk("ab"); a_b = ps.mk("ab", [(0, 1)])
    print("St absorption: St_set(a;b) subset St_set(a||b):", phi_set(ST_steps, a_b) <= phi_set(ST_steps, ab))
    # Boolean expansion law P == Split(P) when phi1(P) empty
    viol = 0
    for name, F in SEMS.items():
        for P in one + two:
            if not ps.size(P) or not ps.seq_irreducible(P): continue
            if any(len(w) == 1 for w in phi_set(F, P)): continue
            spl = set()
            for (a, b), _ in ps.dbar(P).items():
                spl |= phi_set(F, ps.seq(a, b))
            if spl != phi_set(F, P): viol += 1
    print("Boolean expansion law Phi(P) = U_D Phi(P|D ; P|D^c) for irreducible P with phi1(P) empty: violations", viol)

    print("== Part II (pointer ST) ==")
    bad = Counter()
    for P in one:
        W = phi_set(PST, P)
        # coefficient shadow: w in supp iff ext(P, I_w) > 0 ; also linear coefficient
        for w, c in PST(P).items():
            if ps.ext(P, interval_of(w)) != c: bad['coef'] += 1
        lhs = {s for w in W for s in bal_splits(w)}
        rhs = set()
        for (a, b) in ps.delta(P):
            rhs |= {(u, v) for u in phi_set(PST, a) for v in phi_set(PST, b)}
        if lhs != rhs: bad['split'] += 1
    for P in one:
        for Q in one:
            if ps.size(P) + ps.size(Q) > 5 or P > Q: continue
            sh = set()
            for u in phi_set(PST, P):
                for v in phi_set(PST, Q):
                    sh |= shuffle_ptr(u, v)
            if sh != phi_set(PST, ps.par(P, Q)): bad['shuffle'] += 1
            if ps.size(P) and ps.size(Q):
                cc = {u + tuple(x if isinstance(x, tuple) else x + ps.size(P) for x in v)
                      for u in phi_set(PST, P) for v in phi_set(PST, Q)}
                if cc != phi_set(PST, ps.seq(P, Q)): bad['concat'] += 1
    print("(A) Boolean: coefficient=ext, balanced-split law, shuffle law (|P|+|Q|<=5), concat law:", dict(bad) or "all hold")
    # singleton collisions
    by = {}
    for P in one:
        by.setdefault(phi_set(PST, P), []).append(P)
    cls = [c for c in by.values() if len(c) > 1]
    print("(B) singleton collision classes, one label n<=5:", len(cls))
    for c in cls:
        print("    ", [("I" if ps.is_interval(P) else "-") + ("S" if ps.is_sp(P) else "-") + str(P[1]) for P in c])
    sp_coll = [c for c in cls if sum(ps.is_sp(P) for P in c) > 1]
    print("(C) shadow: classes with >1 SP poset:", len(sp_coll))
    iv_coll = [c for c in cls if sum(ps.is_interval(P) for P in c) > 1]
    print("    classes with >1 interval order:", len(iv_coll))
    # Boolean R_{2+2}
    v1 = v2 = 0; tot = 0
    for P in one:
        for (a, b, c, d) in find_22(P):
            tot += 1
            Pa, Pc, Pb = add_rel(P, [(a, d)]), add_rel(P, [(c, b)]), add_rel(P, [(a, d), (c, b)])
            if phi_set(PST, P) != phi_set(PST, Pa) | phi_set(PST, Pc): v1 += 1
            if not phi_set(PST, Pb) <= phi_set(PST, Pa): v2 += 1
    print(f"(B) Boolean straightening supp P = supp P[a<d] u supp P[c<b]: {tot} induced 2+2's, violations {v1}; bowtie term absorbed violations {v2}")
    print("    absorption: supp C2 subset supp A2:", phi_set(PST, ca) <= phi_set(PST, aa), "; C2 != A2 both interval & SP")
    # labelled (pomset) version, labels {a,b} n<=4
    by2 = {}
    for P in two:
        by2.setdefault(phi_set(PST, P), []).append(P)
    cls2 = [c for c in by2.values() if len(c) > 1]
    print("labelled {a,b} n<=4 pointer-ST collision classes:", len(cls2),
          "| with >1 SP:", sum(1 for c in cls2 if sum(ps.is_sp(P) for P in c) > 1))
    for c in cls2[:4]:
        print("    ", c)
    # distinct labels: 2+2 with labels abcd
    P = ps.mk("abcd", [(0, 1), (2, 3)])
    Pa = add_rel(P, [(0, 3)]); Pc = add_rel(P, [(2, 1)])
    print("distinct labels: supp 2+2 == supp N_ad ?", phi_set(PST, P) == phi_set(PST, Pa),
          "; == union:", phi_set(PST, P) == phi_set(PST, Pa) | phi_set(PST, Pc))
    # 2+2 vs N one label, linear
    print("one label 2+2 vs N: supp equal", phi_set(PST, ps.two_two()) == phi_set(PST, ps.N()),
          "| linear equal", PST(ps.two_two()) == PST(ps.N()))
    A, B = ps.c_auto()
    print("C-auto supp equal:", phi_set(PST, A) == phi_set(PST, B), "| only-in-A:", len(phi_set(PST, A) - phi_set(PST, B)),
          "| only-in-B:", len(phi_set(PST, B) - phi_set(PST, A)))
    for name, F in SEMS.items():
        print(f"C-auto Part I {name}_set equal:", phi_set(F, A) == phi_set(F, B))


if __name__ == "__main__":
    main()
