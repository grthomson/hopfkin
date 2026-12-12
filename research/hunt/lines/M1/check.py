"""M1 check: K_C = joint kernel of ext(., Q), Q in C.  Claims (n <= 5, one label):
 (1) dim K_C,n = #posets_n - #C_n
 (2) K_C ideal for par   <=> C hereditary
 (3) K_C coideal          <=> C closed under ordinal sum
 (L) pairing lemma: sum_D ext(P|D,Q1) ext(P|D^c,Q2) = ext(P, Q1;Q2)
 (G) K_C = span of the inclusion-exclusion generators, for the ladder classes
"""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from fractions import Fraction

NMAX = 5
POS = {n: ps.all_posets(n) for n in range(NMAX + 1)}


def factors(P):
    """ordinal-sum factorisation into ;-irreducibles"""
    n = ps.size(P)
    if n == 0:
        return []
    rel = set(P[1])
    best = None
    for D in ps.downsets(P):
        if 0 < len(D) < n and all((a, b) in rel for a in D for b in set(range(n)) - D):
            if best is None or len(D) < len(best):
                best = D
    if best is None:
        return [P]
    return [ps.restrict(P, best)] + factors(ps.restrict(P, set(range(n)) - best))


def width(P):
    n = ps.size(P); rel = set(P[1]); w = 0
    for m in range(1 << n):
        s = [v for v in range(n) if m >> v & 1]
        if all((a, b) not in rel and (b, a) not in rel for a in s for b in s if a != b):
            w = max(w, len(s))
    return w


THREE_ONE = [(0, 1), (1, 2), (0, 2)]
CLASSES = {
    "chain": ps.is_chain,
    "weak": ps.is_weak,
    "semi": lambda P: ps.is_interval(P) and (ps.size(P) < 4 or not ps._has_induced(P, 4, THREE_ONE)),
    "interval": ps.is_interval,
    "SP(N-free)": ps.is_sp,
    "width<=2": lambda P: width(P) <= 2,
    "all": lambda P: True,
    # negative controls
    "antichain": ps.is_antichain,                                   # hereditary, not ;-closed
    "pts;2+2": lambda P: all(ps.size(F) == 1 or F == ps.two_two() for F in factors(P)),  # ;-closed, not hereditary
    "connected|empty": lambda P: ps.size(P) == 0 or ps.is_connected(P),            # ;-closed, not hereditary
}


def hereditary(C):
    for n in range(1, NMAX + 1):
        for P in POS[n]:
            if C(P):
                for v in range(n):
                    if not C(ps.restrict(P, set(range(n)) - {v})):
                        return False
    return True


def seq_closed(C):
    for a in range(1, NMAX):
        for b in range(1, NMAX - a + 1):
            for P in POS[a]:
                for Q in POS[b]:
                    if C(P) and C(Q) and not C(ps.seq(P, Q)):
                        return False
    return True


def kernel(C, n):
    Cn = [Q for Q in POS[n] if C(Q)]
    return ps.nullspace(POS[n], lambda P: {Q: ps.ext(P, Q) for Q in Cn}), Cn


def in_K(C, v):
    """v homogeneous vector; test ext(v, Q) = 0 for all Q in C of that size"""
    if not v:
        return True
    n = ps.size(next(iter(v)))
    return all(sum(c * ps.ext(P, Q) for P, c in v.items()) == 0 for Q in POS[n] if C(Q))


def is_ideal(C, K):
    for a in range(1, NMAX + 1):
        for x in K[a]:
            for b in range(1, NMAX - a + 1):
                for y in POS[b]:
                    if not in_K(C, ps.parv(x, {y: 1})):
                        return False
    return True


def is_coideal(C, K):
    Cs = {n: [Q for Q in POS[n] if C(Q)] for n in range(NMAX + 1)}
    for n in range(1, NMAX + 1):
        for x in K[n]:
            d = {}
            for P, c in x.items():
                for k, m in ps.delta(P).items():
                    d[k] = d.get(k, 0) + c * m
            for k1 in range(n + 1):
                for Q1 in Cs[k1]:
                    for Q2 in Cs[n - k1]:
                        s = sum(c * ps.ext(L, Q1) * ps.ext(R, Q2) for (L, R), c in d.items()
                                if ps.size(L) == k1)
                        if s != 0:
                            return False
    return True


# (L) pairing lemma
okL = True
for n in range(NMAX + 1):
    for P in POS[n]:
        for k in range(n + 1):
            for Q1 in POS[k]:
                for Q2 in POS[n - k]:
                    lhs = sum(m * ps.ext(L, Q1) * ps.ext(R, Q2) for (L, R), m in ps.delta(P).items())
                    if lhs != ps.ext(P, ps.seq(Q1, Q2)):
                        okL = False
print("pairing lemma (L), all P<=5:", okL)

for name, C in CLASSES.items():
    K, dims, cnt = {}, [], []
    okdim = True
    for n in range(NMAX + 1):
        K[n], Cn = kernel(C, n)
        dims.append(len(K[n])); cnt.append(len(Cn))
        okdim &= len(K[n]) == len(POS[n]) - len(Cn)
    print(f"{name:16s} #C={cnt} dimK={dims} dimOK={okdim} hered={hereditary(C)} "
          f"ideal={is_ideal(C, K)} seqclosed={seq_closed(C)} coideal={is_coideal(C, K)}")


# (G) explicit generators: P - P[a<d] - P[c<b] + P[a<d,c<b] etc.
def closure_key(P, extra):
    return ps.mk(P[0], list(P[1]) + extra)


def gens(pat_n, pat, adds):
    """for every induced copy (labelled by sub) of pat in P: sum_{S subset adds} (-1)^|S| P[S]"""
    out = []
    for n in range(pat_n, NMAX + 1):
        for P in POS[n]:
            s = set(P[1])
            for sub in itertools.permutations(range(n), pat_n):
                if all(((sub[i], sub[j]) in s) == ((i, j) in pat)
                       for i in range(pat_n) for j in range(pat_n) if i != j):
                    v = {}
                    for r in range(len(adds) + 1):
                        for S in itertools.combinations(adds, r):
                            Pk = closure_key(P, [(sub[i], sub[j]) for (i, j) in S])
                            v = ps.vadd(v, {Pk: 1}, (-1) ** r)
                    out.append(v)
    return out


G12 = gens(3, [(0, 1)], [(0, 2), (2, 1)])                    # b<c, a free: b<a or a<c
G22 = gens(4, [(0, 1), (2, 3)], [(0, 3), (2, 1)])
G31 = gens(4, THREE_ONE, [(0, 3), (3, 2)])                   # a<b<c, d: a<d or d<c


def same_span(gs, C):
    for n in range(NMAX + 1):
        Kn, _ = kernel(C, n)
        Gn = [g for g in gs if g and ps.size(next(iter(g))) == n]
        if not all(in_K(C, g) for g in Gn):
            return f"gen not in K at n={n}"
        if ps.rank(Gn) != len(Kn):
            return f"rank {ps.rank(Gn)} vs dimK {len(Kn)} at n={n}"
    return "equal"


# 1+1: the 2-element relation is P - P[a<b] - P[b<a] (no joint term: a<b and b<a impossible)
G11 = []
for n in range(2, NMAX + 1):
    for P in POS[n]:
        s = set(P[1])
        for a, b in itertools.combinations(range(n), 2):
            if (a, b) not in s and (b, a) not in s:
                v = ps.vadd({P: 1}, {closure_key(P, [(a, b)]): 1}, -1)
                v = ps.vadd(v, {closure_key(P, [(b, a)]): 1}, -1)
                G11.append(v)
print("chain    K = R_{1+1}:", same_span(G11, CLASSES["chain"]))
print("weak     K = R_{1+2}:", same_span(G12, CLASSES["weak"]))
print("interval K = R_{2+2}:", same_span(G22, CLASSES["interval"]))
print("semi     K = R_{2+2}+R_{3+1}:", same_span(G22 + G31, CLASSES["semi"]))
