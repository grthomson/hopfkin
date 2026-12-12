"""G2-1 shadow review: set-level / Boolean shadow of window-family state series.
Run: python shadow_check.py   (posets <= 5; window enumerations <= 4 statuses, posets <= 4)."""
import sys, itertools
from fractions import Fraction
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

THREE_ONE = [(0, 1), (1, 2), (0, 2)]
def is_semi(P):
    return ps.is_interval(P) and (ps.size(P) < 4 or not ps._has_induced(P, 4, THREE_ONE))

def relW(W):
    return frozenset((s, t) for s in range(len(W)) for t in range(len(W)) if W[s][1] <= W[t][0])

def nested_A(W):  # some window strictly inside another (both ends strict)
    return any(W[t][0] < W[s][0] and W[s][1] < W[t][1] for s in range(len(W)) for t in range(len(W)))

def nested_B(W):  # containment with at least one end strict
    return any(W[t][0] <= W[s][0] and W[s][1] <= W[t][1] and W[s] != W[t]
               for s in range(len(W)) for t in range(len(W)))

def good_on(R, order):  # order: tuple of statuses, position = chain index
    pos = {s: i for i, s in enumerate(order)}
    if any(pos[s] > pos[t] for (s, t) in R):
        return False
    for (s, t) in R:
        for s2 in order:
            for t2 in order:
                if pos[s2] <= pos[s] and pos[t] <= pos[t2] and (s2, t2) not in R:
                    return False
    return True

def relabel_canon(R, k):
    best = None
    for p in itertools.permutations(range(k)):
        key = tuple(sorted((p[s], p[t]) for (s, t) in R))
        if best is None or key < best:
            best = key
    return best

def good_rels(k):  # good R on chain 0..k-1: r_s monotone, r_s in [s, k]
    out = []
    def rec(s, lo, acc):
        if s == k:
            out.append(frozenset((a, t) for a in range(k) for t in range(k) if acc[a] <= t)); return
        for r in range(max(lo, s), k + 1):
            rec(s + 1, r, acc + [r])
    rec(0, 0, [])
    return out

def windows(k, M):
    ws = [(l, r) for l in range(M + 1) for r in range(l, M + 1)]
    return itertools.combinations_with_replacement(ws, k)

# ------------------------------------------------------------ states
def states(P, R, k):
    n = ps.size(P)
    rel = P[1]
    out = []
    for f in itertools.product(range(k), repeat=n):
        if all((f[a], f[b]) in R for (a, b) in rel):
            out.append(f)
    return out

def part1():
    print("== Part 1: good <-> proper window family (k <= 4, endpoints in [0,2k])")
    for k in range(1, 5):
        realised = {}  # canon R -> (any, properA, properB)
        for W in windows(k, 2 * k):
            R = relW(W)
            c = relabel_canon(R, k)
            a, pa, pb = realised.get(c, (False, False, False))
            realised[c] = (True, pa or not nested_A(W), pb or not nested_B(W))
        goodset = set(relabel_canon(R, k) for R in good_rels(k))
        isgood = {c: any(good_on(set(c), o) for o in itertools.permutations(range(k))) for c in realised}
        bad = [c for c in goodset if c not in realised or not realised[c][1]]
        badA = [c for c in realised if isgood[c] != realised[c][1]]
        badB = [c for c in realised if isgood[c] != realised[c][2]]
        print(f" k={k}: window relations {len(realised)}, good (up to relabel) {len(goodset)}, "
              f"good-not-properA-realised {len(bad)}, mismatch(good vs properA) {len(badA)}, mismatch(good vs properB) {len(badB)}")

def win_rels(k):
    seen = set(); out = []
    for W in windows(k, 2 * k):
        R = relW(W); c = relabel_canon(R, k)
        if c not in seen:
            seen.add(c); out.append(frozenset(c))
    return out

def part2_3():
    print("== Parts 2-3: state bijections (set level), posets <= 4, W1,W2 window families k <= 2, endpoints <= 2")
    fams = [W for k in (1, 2) for W in windows(k, 2)]
    bad2 = bad3 = bad3p = 0; tests = 0
    Ps = [P for n in range(1, 5) for P in ps.all_posets(n)]
    for W1 in fams:
        for W2 in fams:
            sh = max(r for (_, r) in W1) + 1  # strictly after
            W12 = list(W1) + [(l + sh, r + sh) for (l, r) in W2]
            R1, R2, R12 = relW(W1), relW(W2), relW(W12)
            k1 = len(W1)
            for P in Ps:
                tests += 1
                S = set(states(P, R12, len(W12)))
                n = ps.size(P)
                # bijection with pairs: f restricted to D is W1-state, complement W2-state
                Tp = set()
                for D in ps.downsets(P):
                    Dl = sorted(D); Cl = sorted(set(range(n)) - D)
                    for g in itertools.product(range(k1), repeat=len(Dl)):
                        for h in itertools.product(range(len(W2)), repeat=len(Cl)):
                            f = [None] * n
                            for v, x in zip(Dl, g): f[v] = x
                            for v, x in zip(Cl, h): f[v] = x + k1
                            f = tuple(f)
                            ok1 = all((f[a], f[b]) in R1 for (a, b) in P[1] if a in D and b in D)
                            ok2 = all((f[a] - k1, f[b] - k1) in R2 for (a, b) in P[1] if a not in D and b not in D)
                            if ok1 and ok2: Tp.add(f)
                if S != Tp: bad2 += 1
    print(f" part2: {tests} (W1,W2,P) triples, bijection failures {bad2}")
    # part 3: (L,U) index law for arbitrary (incl. nested) windows, P;Q and P||Q, |P|+|Q| <= 5
    fams3 = [W for k in (1, 2, 3) for W in windows(k, 4)]
    small = [P for n in range(1, 4) for P in ps.all_posets(n)]
    t3 = 0
    for W in fams3:
        R = relW(W); k = len(W)
        def idx(f): return (min(W[x][0] for x in f), max(W[x][1] for x in f))
        for P in small:
            for Q in small:
                if ps.size(P) + ps.size(Q) > 5: continue
                t3 += 1
                SP, SQ = states(P, R, k), states(Q, R, k)
                # seq: concatenated labelling of seq(P,Q) differs from canon; test directly
                nP = ps.size(P)
                pairs_seq = {(f + g) for f in SP for g in SQ if idx(f)[1] <= idx(g)[0]}
                direct_seq = set()
                for f in SP:
                    for g in SQ:
                        if all((a, b) in R for a in f for b in g): direct_seq.add(f + g)
                if pairs_seq != direct_seq: bad3 += 1
                if any(idx(fg) != (idx(fg[:nP])[0], idx(fg[nP:])[1]) for fg in direct_seq): bad3 += 1
                # par: index is (min,max) -- trivially; check Boolean/count law equality
                Mpar = defaultdict(int)
                for f in SP:
                    for g in SQ:
                        a, b = idx(f), idx(g); Mpar[(min(a[0], b[0]), max(a[1], b[1]))] += 1
                Spar = states(ps.par(P, Q), R, k)
                Mdir = defaultdict(int)
                for h in Spar: Mdir[idx(h)] += 1
                if dict(Mpar) != dict(Mdir): bad3p += 1
    print(f" part3: {t3} (W,P,Q) triples incl. nested W (k<=3, endpoints<=4): seq failures {bad3}, par failures {bad3p}")

# ------------------------------------------------------------ part 4
def functionals(n, rels_by_k):
    """(R,k) list; coefficient functionals = full-support content vectors"""
    return [(R, k) for k in range(1, n + 1) for R in rels_by_k[k]]

_SC = {}
def table(P, fam, weighted):
    v = {}
    n = ps.size(P)
    for i, (R, k) in enumerate(fam):
        cnt = defaultdict(int)
        key = (P, R, k)
        if key not in _SC: _SC[key] = states(P, R, k)
        for f in _SC[key]:
            if weighted:
                c = tuple(f.count(s) for s in range(k))
                if 0 in c: continue
            else:
                if len(set(f)) < k: continue
                c = ()
            cnt[c] += 1
        for c, m in cnt.items(): v[(i, c)] = m
    return v

def rank(rows):
    keys = sorted({k for r in rows for k in r})
    M = [[Fraction(r.get(k, 0)) for k in keys] for r in rows]
    rk = 0; cols = len(keys)
    for c in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                fct = M[i][c] / M[rk][c]
                M[i] = [x - fct * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk

def part4(maxn, name, rels_by_k, cls):
    print(f"== Part 4 [{name}]")
    for n in range(1, maxn + 1):
        Ps = ps.all_posets(n)
        fam = functionals(n, rels_by_k)
        for weighted in (True, False):
            T = {P: table(P, fam, weighted) for P in Ps}
            rk = rank([T[P] for P in Ps])
            basis = [P for P in Ps if cls(P)]
            rkb = rank([T[P] for P in basis])
            # Boolean shadow: support sets
            supp = {P: frozenset(k for k, m in T[P].items() if m) for P in Ps}
            classes = defaultdict(list)
            for P in Ps: classes[supp[P]].append(P)
            # Boolean 'basis': is each support a union of supports of class members it contains?
            bsupp = [supp[B] for B in basis]
            unions = sum(1 for P in Ps if not cls(P) and
                         frozenset().union(*[s for s in bsupp if s <= supp[P]]) == supp[P])
            joinirr = sum(1 for B in basis if frozenset().union(*[s for s in bsupp if s < supp[B]]) != supp[B])
            # linear-pair identifications P - Q in kernel
            pairs = sum(1 for P, Q in itertools.combinations(Ps, 2) if T[P] == T[Q])
            print(f" n={n} {'weighted' if weighted else 'unweighted'}: posets {len(Ps)}, rank {rk}, "
                  f"kernel dim {len(Ps) - rk}, basis-class size {len(basis)} (rank {rkb}); "
                  f"N-identified pairs {pairs}; Boolean classes {len(classes)}; "
                  f"non-basis supports = union of basis supports {unions}/{len(Ps) - len(basis)}; "
                  f"basis supports join-irreducible {joinirr}/{len(basis)}")
            if n == 4 and weighted:
                for s, L in classes.items():
                    if len(L) > 1: print("   Boolean-identified:", [P[1] for P in L])

if __name__ == "__main__" and "cauto" not in sys.argv[0]:
    part1()
    part2_3()
    good = {k: good_rels(k) for k in range(1, 6)}
    part4(5, "good, k <= n", good, is_semi)
    wins = {k: win_rels(k) for k in range(1, 5)}
    part4(4, "all window families, k <= n", wins, ps.is_interval)
