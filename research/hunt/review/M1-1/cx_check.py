"""M1-1 counterexample checks. Exhaustive over unlabelled posets n <= 5 (no sampling)."""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

NMAX = 5
POS = {n: ps.all_posets(n) for n in range(NMAX + 1)}
ALL = [P for n in range(NMAX + 1) for P in POS[n]]
print("counts", [len(POS[n]) for n in range(NMAX + 1)])

_ext = {}
def ext(P, Q):
    k = (P, Q)
    if k not in _ext:
        _ext[k] = ps.ext(P, Q)
    return _ext[k]

def extv(x, Q):
    return sum(c * ext(P, Q) for P, c in x.items())

# ---------------- (0) pairing identities and perfectness
bad = 0
for n in range(NMAX + 1):
    for P in POS[n]:
        dP = ps.delta(P)
        for k in range(n + 1):
            for Q1 in POS[k]:
                for Q2 in POS[n - k]:
                    lhs = sum(m * ext(a, Q1) * ext(b, Q2) for (a, b), m in dP.items())
                    if lhs != ext(P, ps.seq(Q1, Q2)):
                        bad += 1
print("(0a) sum_D ext(P|D,Q1)ext(P|Dc,Q2)=ext(P,Q1;Q2) failures:", bad)
bad = 0
for n in range(NMAX + 1):
    for Q in POS[n]:
        subs = [frozenset(s) for r in range(n + 1) for s in itertools.combinations(range(n), r)]
        for k in range(n + 1):
            for P in POS[k]:
                for P2 in POS[n - k]:
                    rhs = sum(ext(P, ps.restrict(Q, S)) * ext(P2, ps.restrict(Q, set(range(n)) - S))
                              for S in subs if len(S) == k)
                    if ext(ps.par(P, P2), Q) != rhs:
                        bad += 1
print("(0b) ext(P||P',Q)=sum_S ext(P,Q|S)ext(P',Q|Sc) failures:", bad)
print("(0c) rank of ext matrix vs #posets:",
      [(ps.rank([{Q: ext(P, Q) for Q in POS[n]} for P in POS[n]]), len(POS[n])) for n in range(NMAX + 1)])

# ---------------- classes
def hered_of(pred):
    return pred
def width(P):
    n = ps.size(P); s = set(P[1]); w = 0
    for r in range(n + 1):
        for sub in itertools.combinations(range(n), r):
            if all((a, b) not in s and (b, a) not in s for a in sub for b in sub if a != b):
                w = max(w, r)
    return w
pt = ps.chain(1); A2 = ps.antichain(2); c2 = ps.chain(2)
one_two = ps.par(pt, c2)
def words(gens):
    W = {ps.EMPTY}
    ch = True
    while ch:
        ch = False
        for w in list(W):
            for g in gens:
                v = ps.seq(w, g)
                if ps.size(v) <= NMAX and v not in W:
                    W.add(v); ch = True
    return W
W_pt12 = words([pt, one_two])
CLASSES = {
    "all": lambda P: True,
    "chains": ps.is_chain,
    "weak": ps.is_weak,
    "semi": lambda P: ps.is_interval(P) and (ps.size(P) < 4 or not ps._has_induced(P, 4, [(0, 1), (1, 2), (0, 2)])),
    "interval": ps.is_interval,
    "SP": ps.is_sp,
    "Forb(3+1)": lambda P: ps.size(P) < 4 or not ps._has_induced(P, 4, [(0, 1), (1, 2), (0, 2)]),
    "width<=1": lambda P: width(P) <= 1,
    "width<=2": lambda P: width(P) <= 2,
    "width<=3": lambda P: width(P) <= 3,
    "antichains": ps.is_antichain,
    "forests": ps.is_forest_rootmax,
    "words(pt,1+2)": lambda P: P in W_pt12,
    "antichains+{1+2}": lambda P: ps.is_antichain(P) or P == one_two,
    "connected+{0,pt}": lambda P: ps.size(P) <= 1 or ps.is_connected(P),
    "Forb(N)+not-hered: SP or N": lambda P: ps.is_sp(P) or P == ps.N(),
}

def Kbasis(C, n):
    Cn = [Q for Q in POS[n] if C(Q)]
    return ps.nullspace(POS[n], lambda P: {Q: ext(P, Q) for Q in Cn}), Cn

def is_hered(C):
    for P in ALL:
        if C(P):
            n = ps.size(P)
            for r in range(n):
                for S in itertools.combinations(range(n), r):
                    if not C(ps.restrict(P, S)):
                        return False
    return True

def is_seqclosed(C):
    for P in ALL:
        for Q in ALL:
            if ps.size(P) + ps.size(Q) <= NMAX and C(P) and C(Q) and not C(ps.seq(P, Q)):
                return False
    return True

def ideal_test(C):
    for n in range(NMAX + 1):
        Cn = [Q for Q in POS[n] if C(Q)]
        for k in range(n + 1):
            K, _ = Kbasis(C, k)
            for x in K:
                for P in POS[n - k]:
                    y = ps.parv(x, {P: 1})
                    if any(extv(y, Q) != 0 for Q in Cn):
                        return False
    return True

def coideal_test(C):
    for n in range(NMAX + 1):
        K, _ = Kbasis(C, n)
        for x in K:
            for k in range(n + 1):
                for Q1 in POS[k]:
                    if not C(Q1): continue
                    for Q2 in POS[n - k]:
                        if not C(Q2): continue
                        v = sum(c * m * ext(a, Q1) * ext(b, Q2)
                                for P, c in x.items() for (a, b), m in ps.delta(P).items())
                        if v != 0:
                            return False
    return True

def minimal_nonmembers(C):
    out = []
    for P in ALL:
        if not C(P):
            n = ps.size(P)
            if all(C(ps.restrict(P, S)) for S in itertools.combinations(range(n), n - 1)) if n else True:
                out.append(P)
    return out

print("\n(1) class battery, n<=5: hered, ;-closed, ideal, coideal, dims ok, [hered: all minimal forbidden ;-irreducible]")
mismatch = []
for name, C in CLASSES.items():
    h, s = is_hered(C), is_seqclosed(C)
    I, Co = ideal_test(C), coideal_test(C)
    dims = all(len(Kbasis(C, n)[0]) == len(POS[n]) - sum(1 for Q in POS[n] if C(Q)) for n in range(NMAX + 1))
    extra = ""
    if h:
        mins = minimal_nonmembers(C)
        irr = all(ps.seq_irreducible(F) for F in mins)
        extra = f" minforb_sizes={[ps.size(F) for F in mins]} all_irred={irr} (irred==;closed: {irr == s})"
        if irr != s: mismatch.append(name)
    if h != I or s != Co: mismatch.append(name)
    print(f"  {name:28s} hered={h!s:5} seq={s!s:5} ideal={I!s:5} coideal={Co!s:5} dims={dims}{extra}")
print("  mismatches:", mismatch)

# ---------------- (1') exhaustive over all iso-closed classes C with emptyset, truncated to degree <= 3
SMALL = [P for n in range(1, 4) for P in POS[n]]
mm = 0; cnt = 0
for mask in range(1 << len(SMALL)):
    S = {ps.EMPTY} | {SMALL[i] for i in range(len(SMALL)) if mask >> i & 1}
    C = lambda P, S=S: P in S
    # degree-<=3 versions
    h = all(C(ps.restrict(P, T)) for P in S for r in range(ps.size(P)) for T in itertools.combinations(range(ps.size(P)), r))
    s = all(ps.seq(P, Q) in S for P in S for Q in S if ps.size(P) + ps.size(Q) <= 3)
    I = True; Co = True
    for n in range(4):
        Cn = [Q for Q in POS[n] if C(Q)]
        for k in range(n + 1):
            K = ps.nullspace(POS[k], lambda P: {Q: ext(P, Q) for Q in POS[k] if C(Q)})
            for x in K:
                for P in POS[n - k]:
                    y = ps.parv(x, {P: 1})
                    if any(extv(y, Q) != 0 for Q in Cn): I = False
        K = ps.nullspace(POS[n], lambda P: {Q: ext(P, Q) for Q in Cn})
        for x in K:
            for Q1 in S:
                for Q2 in S:
                    if ps.size(Q1) + ps.size(Q2) == n:
                        v = sum(c * m * ext(a, Q1) * ext(b, Q2) for P, c in x.items() for (a, b), m in ps.delta(P).items())
                        if v: Co = False
    cnt += 1
    if h != I or s != Co: mm += 1
print(f"\n(1') all {cnt} iso-closed classes truncated at degree 3: criterion mismatches = {mm}")

# ---------------- (2) ladder kernels as spans of pattern generators
def addrel(P, extra):
    n = ps.size(P)
    r = ps.tclose(n, set(P[1]) | set(extra))
    if any((a, a) in r for a in range(n)): return None
    return ps.canon(P[0], tuple(sorted(r)))

def gens(P, pat):
    n = ps.size(P); s = set(P[1]); out = []
    comp = lambda a, b: (a, b) in s or (b, a) in s
    for t in itertools.permutations(range(n), {"11": 2, "12": 3, "22": 4, "31": 4}[pat]):
        if pat == "11":
            x, y = t
            if comp(x, y): continue
            terms = [(P, 1), (addrel(P, [(x, y)]), -1), (addrel(P, [(y, x)]), -1)]
        elif pat == "12":
            x, y, z = t
            if not ((y, z) in s and not comp(x, y) and not comp(x, z)): continue
            terms = [(P, 1), (addrel(P, [(x, z)]), -1), (addrel(P, [(y, x)]), -1), (addrel(P, [(y, x), (x, z)]), 1)]
        elif pat == "22":
            a, b, c, d = t
            if not ((a, b) in s and (c, d) in s and not comp(a, c) and not comp(a, d) and not comp(b, c) and not comp(b, d)): continue
            terms = [(P, 1), (addrel(P, [(a, d)]), -1), (addrel(P, [(c, b)]), -1), (addrel(P, [(a, d), (c, b)]), 1)]
        else:
            a, b, c, d = t
            if not ((a, b) in s and (b, c) in s and not any(comp(d, v) for v in (a, b, c))): continue
            terms = [(P, 1), (addrel(P, [(a, d)]), -1), (addrel(P, [(d, c)]), -1), (addrel(P, [(a, d), (d, c)]), 1)]
        v = {}
        for Q, c0 in terms:
            v = ps.vadd(v, {Q: c0})
        out.append(v)
    return out

LADDER = [("chains", ["11"]), ("weak", ["12"]), ("semi", ["22", "31"]), ("interval", ["22"]), ("Forb(3+1)", ["31"])]
print("\n(2) ladder: span(pattern generators) vs K_C, n<=5  [in K?, rank R, dim K]")
for name, pats in LADDER:
    C = CLASSES[name]; row = []
    for n in range(NMAX + 1):
        G = [g for P in POS[n] for p in pats for g in gens(P, p)]
        Cn = [Q for Q in POS[n] if C(Q)]
        inK = all(extv(g, Q) == 0 for g in G for Q in Cn)
        row.append((inK, ps.rank(G), len(POS[n]) - len(Cn)))
    print(f"  {name:10s} {pats}: {row}")
# lattice: K_{C1 cap C2} = K_C1 + K_C2
row = []
for n in range(NMAX + 1):
    Ki, _ = Kbasis(CLASSES["interval"], n); K3, _ = Kbasis(CLASSES["Forb(3+1)"], n); Ks, _ = Kbasis(CLASSES["semi"], n)
    row.append((ps.rank(Ki + K3), len(Ks), ps.rank(Ki + K3 + Ks)))
print("  K_int + K_Forb(3+1) vs K_semi (rank sum, dim semi, rank all):", row)

# ---------------- (3) ABS of antichain character
from math import factorial
def comps(n):
    if n == 0: yield (); return
    for k in range(1, n + 1):
        for r in comps(n - k): yield (k,) + r
def abs_vec(P):
    n = ps.size(P); out = {}
    for al in comps(n):
        Q = ps.EMPTY; den = 1
        for a in al:
            Q = ps.seq(Q, ps.antichain(a)); den *= factorial(a)
        v = Fraction(ext(P, Q), den)
        if v: out[al] = v
    return out
row = []
for n in range(NMAX + 1):
    Kabs = ps.nullspace(POS[n], abs_vec); Kw, _ = Kbasis(CLASSES["weak"], n)
    row.append((len(POS[n]) - len(Kabs), 2 ** max(n - 1, 0) if n else 1, ps.rank(Kabs + Kw) == len(Kw) == len(Kabs)))
print("\n(3) ABS(zeta_antichain): (rank, 2^(n-1), ker==K_weak):", row)
print("    #semi_4, #interval_4 =", sum(CLASSES["semi"](Q) for Q in POS[4]), sum(CLASSES["interval"](Q) for Q in POS[4]))

# ---------------- C-N
KSP, _ = Kbasis(CLASSES["SP"], 4)
print("\n(C-N) dim K_SP,4 =", len(KSP), "; terms:", [len(x) for x in KSP], "; N in support:", [ps.N() in x for x in KSP])
print("      #SP_5 =", sum(ps.is_sp(Q) for Q in POS[5]))
bow = ps.seq(A2, A2)
rel = ps.vadd(ps.vadd({ps.two_two(): 1}, {ps.N(): -2}), {bow: 1})
print("      2+2 - 2N + bowtie in K_IO:", all(extv(rel, Q) == 0 for Q in POS[4] if ps.is_interval(Q)),
      "; N interval:", ps.is_interval(ps.N()))

# ---------------- C-auto
A, B = ps.c_auto(); c6 = ps.chain(6)
print("(C-auto) e(A), e(B) =", ps.ext(A, c6), ps.ext(B, c6))
