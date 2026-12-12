"""S2S8 counterexample review: encodings SF/Dyck (pointer-free split traces) vs pointer ST words.
Range: all unlabelled posets n <= 5, plus the named controls (size 6 for C-auto).
Run: python check.py
"""
import sys, itertools
from collections import Counter
from functools import lru_cache
from fractions import Fraction
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

EMPTY = ps.EMPTY
NMAX = 5
POS = {n: ps.all_posets(n) for n in range(NMAX + 1)}

# ------------------------------------------------------------------ encodings


def preds(P):
    n = ps.size(P)
    return [frozenset(a for (a, b) in P[1] if b == v) for v in range(n)]


@lru_cache(maxsize=None)
def ptr(P):
    """pointer ST words: '+' per start, k (int) per termination of the k-th started slot"""
    n = ps.size(P); pr = preds(P)

    @lru_cache(maxsize=None)
    def go(done, active, started):
        # done: frozenset, active: tuple of (elem, slot), started: frozenset
        if len(done) == n:
            return {(): 1}
        out = Counter()
        s = len(started)
        for x in range(n):
            if x not in started and pr[x] <= done:
                for w, c in go(done, tuple(sorted(active + ((x, s),))), started | {x}).items():
                    out[(-1,) + w] += c
        for i, (x, k) in enumerate(active):
            for w, c in go(done | {x}, active[:i] + active[i + 1:], started).items():
                out[(k,) + w] += c
        return dict(out)
    return go(frozenset(), (), frozenset())


def forget(word):
    return tuple('+' if e == -1 else '-' for e in word)


@lru_cache(maxsize=None)
def dyck(P):
    """pointer-free start/finish words (split traces; one label = Dyck words)"""
    out = Counter()
    for w, c in ptr(P).items():
        out[forget(w)] += c
    return dict(out)


@lru_cache(maxsize=None)
def log(P):
    return {('a',) * ps.size(P): sum(ps.linear_extensions(P).values())} if ps.size(P) else {(): 1}


@lru_cache(maxsize=None)
def step(P):
    """step sequences, one label: word = tuple of block sizes"""
    n = ps.size(P); pr = preds(P)

    @lru_cache(maxsize=None)
    def go(done):
        if len(done) == n:
            return {(): 1}
        mins = [x for x in range(n) if x not in done and pr[x] <= done]
        out = Counter()
        for r in range(1, len(mins) + 1):
            for B in itertools.combinations(mins, r):
                for w, c in go(done | frozenset(B)).items():
                    out[(r,) + w] += c
        return dict(out)
    return go(frozenset())


def is_balanced(prefix):
    return sum(1 for e in prefix if e in ('+', -1)) * 2 == len(prefix)


def prime_ST(w):
    return all(not is_balanced(w[:i]) for i in range(1, len(w)))


ENC = {
    "Log": (log, lambda w: len(w) == 1),
    "St": (step, lambda w: len(w) == 1),
    "SF/Dyck": (dyck, prime_ST),
    "ST/ptr": (ptr, prime_ST),
}


def linv(f, v):
    return ps.lin(f, v)


def phi1(f, isprime):
    return lambda P: {w: c for w, c in f(P).items() if isprime(w)}


def span_rank(vs):
    return ps.rank(vs)


def basis_of(vs):
    """independent subset (as list) of vectors"""
    out = []
    for v in vs:
        if ps.rank(out + [v]) > len(out):
            out.append(v)
    return out


def in_span(vs, v):
    return ps.rank(vs + [v]) == ps.rank(vs)


report = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); report.append(s)


# ------------------------------------------------------------------ Part I structure checks
say("== Part I structure, n <= 5 ==")
irr = {n: [P for P in POS[n] if ps.seq_irreducible(P)] for n in range(1, NMAX + 1)}
say("#posets", [len(POS[n]) for n in range(NMAX + 1)], "#;-irreducible", [len(irr[n]) for n in range(1, NMAX + 1)])

# ui law
bad = 0
for n in range(1, 5):
    for m in range(1, 5 - n + 1):
        for P in POS[n]:
            for Q in POS[m]:
                lhs = ps.delta(ps.seq(P, Q))
                rhs = {}
                for (a, b), c in ps.delta(P).items():
                    rhs = ps.vadd(rhs, {(a, ps.seq(b, Q)): 1}, c)
                for (a, b), c in ps.delta(Q).items():
                    rhs = ps.vadd(rhs, {(ps.seq(P, a), b): 1}, c)
                rhs = ps.vadd(rhs, {(P, Q): 1}, -1)
                if ps.vadd(lhs, rhs, -1):
                    bad += 1
say("ui law failures (|P|+|Q|<=5):", bad)


def dbar_v(v):
    out = {}
    for P, c in v.items():
        out = ps.vadd(out, ps.dbar(P), c)
    return out


for n in range(1, NMAX + 1):
    prim_dim = len(ps.nullspace(POS[n], lambda P: ps.dbar(P)))
    es = [ps.eul(P) for P in irr[n]]
    nonprim = sum(1 for e in es if dbar_v(e))
    lead_ok = all(e.get(P) == 1 and all(ps.seq_irreducible(Q) is False for Q in e if Q != P)
                  for P, e in zip(irr[n], es))
    say(f"n={n}: dim Prim_n={prim_dim}, #irr={len(irr[n])}, e(P) nonprimitive={nonprim}, "
        f"rank e(P)={ps.rank(es)}, e(P)=P+composites: {lead_ok}")

# ------------------------------------------------------------------ kernels and axiom counts per encoding
say("\n== kernels, axiom counts, kernel lemma (ker = ideal<U>) ==")
KER = {}
for name, (f, isprime) in ENC.items():
    p1 = phi1(f, isprime)
    dims, axf, axd, lemma = [], [], [], []
    KER[name] = {}
    U = {}
    for n in range(1, NMAX + 1):
        K = ps.nullspace(POS[n], f)
        KER[name][n] = K
        dims.append(len(K))
        # formula: dim Prim_n - rank phi1|H_n
        prim_dim = len(irr[n])
        r1 = ps.rank([p1(P) for P in POS[n]])
        axf.append(prim_dim - r1)
        # U_n = ker phi1 on Prim_n (basis e(P))
        es = [ps.eul(P) for P in irr[n]]
        Un = ps.nullspace(list(range(len(es))), lambda i: linv(p1, es[i]))
        U[n] = [ps.lin(lambda i: es[i], u) for u in Un]
        # lower ideal in degree n
        low = []
        for m in range(1, n):
            for u in U[m]:
                for a in range(0, n - m + 1):
                    for X in POS[a]:
                        for Y in POS[n - m - a]:
                            low.append(ps.seqv(ps.seqv({X: 1}, u), {Y: 1}))
        axd.append(len(K) - ps.rank(low))
        # ideal generated by U_{<=n} in degree n equals ker_n ?
        gen = low + U[n]
        ok_in = all(not linv(f, g) for g in gen)
        lemma.append(ok_in and ps.rank(gen) == len(K))
    say(f"{name}: dim ker_n (n=1..5) = {dims}; axioms formula = {axf}; axioms direct = {axd}; ker==<U> : {lemma}")

# ------------------------------------------------------------------ reconciliation
say("\n== reconciliation n=4,5 ==")
for n in (4, 5):
    io = [P for P in POS[n] if ps.is_interval(P)]
    sp = [P for P in POS[n] if ps.is_sp(P)]
    for name in ("SF/Dyck", "ST/ptr"):
        f = ENC[name][0]
        say(f"n={n} {name}: #posets={len(POS[n])} dim ker={len(KER[name][n])} | "
            f"IO rows={len(io)} rank={ps.rank([f(P) for P in io])} | SP rows={len(sp)} rank={ps.rank([f(P) for P in sp])}")

N4, TT, = ps.N(), ps.two_two()
bow = ps.mk("aaaa", [(0, 2), (0, 3), (1, 2), (1, 3)])
rel = {TT: 1, N4: -2, bow: 1}
say("Phi_ptr(2+2 - 2N + bowtie) == 0:", not linv(ptr, rel), "; Phi_dyck == 0:", not linv(dyck, rel))
name_of = {}
for P in POS[4]:
    name_of[P] = P
K4 = KER["SF/Dyck"][4]
say("Dyck ker_4 basis:")
for k in K4:
    say("   ", {str(P[1]): str(c) for P, c in k.items()})
# a kernel vector avoiding 2+2 (hence in span IO), and one avoiding N (in span SP)
sp4 = [P for P in POS[4] if ps.is_sp(P)]
io4 = [P for P in POS[4] if ps.is_interval(P)]
kio = ps.nullspace(io4, dyck)
ksp = ps.nullspace(sp4, dyck)
say("Dyck kernel inside span(IO_4):", [{str(P[1]): str(c) for P, c in k.items()} for k in kio])
say("Dyck kernel inside span(SP_4):", [{str(P[1]): str(c) for P, c in k.items()} for k in ksp])
say("Pointer kernel inside span(IO_4):", len(ps.nullspace(io4, ptr)), " inside span(SP_4):", len(ps.nullspace(sp4, ptr)))
say("Is the Dyck SP/IO kernel vector a Log-type law? Log(it)=", linv(log, kio[0]) if kio else None,
    " St(it)=", linv(step, kio[0]) if kio else None)

# ------------------------------------------------------------------ Part II checks
say("\n== Part II (A),(B), bi-ideal, straightening, (C), ladder; n <= 5 ==")


def induced_22(P):
    n = ps.size(P); s = set(P[1])
    for a, b, c, d in itertools.permutations(range(n), 4):
        if (a, b) in s and (c, d) in s and all((x, y) not in s and (y, x) not in s
                                                 for x, y in [(a, c), (a, d), (b, c), (b, d)]):
            yield a, b, c, d


def add(P, pairs):
    return ps.mk(P[0], list(P[1]) + pairs)


def rel22(P, q):
    a, b, c, d = q
    return ps.vadd(ps.vadd(ps.vadd({P: 1}, {add(P, [(a, d)]): 1}, -1), {add(P, [(c, b)]): 1}, -1),
                   {add(P, [(a, d), (c, b)]): 1})


R = {n: [rel22(P, q) for P in POS[n] for q in induced_22(P)] for n in range(NMAX + 1)}


def renum(w):
    mp = {}; out = []; s = 0
    for e in w:
        if e == -1:
            out.append(-1); s += 1
        else:
            out.append(e)
    # shift: slots in suffix start at min index used
    ks = [e for e in w if e != -1]
    if not ks:
        return tuple(out)
    base = min(ks)
    return tuple(e if e == -1 else e - base for e in out)


def wdelta(w):
    out = Counter()
    for i in range(len(w) + 1):
        if is_balanced(w[:i]):
            out[(renum(w[:i]), renum(w[i:]))] += 1
    return out


def shuffle(u, v):
    out = Counter()
    L = len(u) + len(v)
    for pos in itertools.combinations(range(L), len(u)):
        pos = set(pos); iu = iv = 0; mp = {}; s = 0; w = []
        for t in range(L):
            if t in pos:
                e = u[iu]; src = 0; iu += 1
            else:
                e = v[iv]; src = 1; iv += 1
            if e == -1:
                cnt = sum(1 for (sr, _) in mp if sr == src)
                mp[(src, cnt)] = s; s += 1; w.append(-1)
            else:
                w.append(mp[(src, e)])
        out[tuple(w)] += 1
    return out


def concat(u, v):
    k = sum(1 for e in u if e == -1)
    return u + tuple(e if e == -1 else e + k for e in v)


@lru_cache(maxsize=None)
def Iw(w):
    n = sum(1 for e in w if e == -1)
    st, tm = {}, {}; s = 0
    for t, e in enumerate(w):
        if e == -1:
            st[s] = t; s += 1
        else:
            tm[e] = t
    return ps.mk('a' * n, [(i, j) for i in range(n) for j in range(n) if tm[i] < st[j]])


bad_co = bad_coef = bad_par = bad_seq = 0
for n in range(1, NMAX + 1):
    allw = set(ptr(ps.antichain(n)))
    for P in POS[n]:
        F = ptr(P)
        lhs = Counter()
        for w, c in F.items():
            for k, m in wdelta(w).items():
                lhs[k] += c * m
        rhs = Counter()
        for (a, b), c in ps.delta(P).items():
            for wa, ca in ptr(a).items():
                for wb, cb in ptr(b).items():
                    rhs[(wa, wb)] += c * ca * cb
        if +lhs != +rhs:
            bad_co += 1
        for w in allw:
            if F.get(w, 0) != ps.ext(P, Iw(w)):
                bad_coef += 1
for n in range(1, 4):
    for m in range(1, NMAX - n + 1):
        for P in POS[n]:
            for Q in POS[m]:
                sh = Counter()
                for u, cu in ptr(P).items():
                    for v, cv in ptr(Q).items():
                        for w, c in shuffle(u, v).items():
                            sh[w] += cu * cv * c
                if +sh != +Counter(ptr(ps.par(P, Q))):
                    bad_par += 1
                cc = Counter()
                for u, cu in ptr(P).items():
                    for v, cv in ptr(Q).items():
                        cc[concat(u, v)] += cu * cv
                if +cc != +Counter(ptr(ps.seq(P, Q))):
                    bad_seq += 1
say(f"(A) coalgebra failures={bad_co}, coefficient!=ext(P,I_w) failures={bad_coef}, "
    f"par->shuffle failures={bad_par}, seq->concat failures={bad_seq}")

for n in range(1, NMAX + 1):
    io = [P for P in POS[n] if ps.is_interval(P)]
    rk = ps.rank(R[n]) if R[n] else 0
    inker = all(not linv(ptr, r) for r in R[n])
    say(f"(B) n={n}: #posets={len(POS[n])} #IO={len(io)} dim ker ptr={len(KER['ST/ptr'][n])} "
        f"rank R22={rk} R22 in ker: {inker} rank ptr|IO={ps.rank([ptr(P) for P in io])}")


# straightening termination + correctness
@lru_cache(maxsize=None)
def straighten(P):
    for q in induced_22(P):
        a, b, c, d = q
        out = {}
        for Q, c0 in [(add(P, [(a, d)]), 1), (add(P, [(c, b)]), 1), (add(P, [(a, d), (c, b)]), -1)]:
            assert len(Q[1]) > len(P[1])
            out = ps.vadd(out, dict(straighten(Q)), c0)
        return tuple(sorted(out.items()))
    return ((P, 1),)


bad_st = 0
for n in range(NMAX + 1):
    for P in POS[n]:
        s = dict(straighten(P))
        if not all(ps.is_interval(Q) for Q in s) or ps.vadd(ptr(P), linv(ptr, s), -1):
            bad_st += 1
say("straightening: relation count strictly increases (asserted); failures (non-IO or Phi mismatch):", bad_st)

# bi-ideal: R || Q in R ; Delta(R) in R(x)V + V(x)R  <=>  (pi (x) pi)Delta r = 0 with pi via ptr (ker ptr = R)
bad_id = bad_coid = 0
for n in range(4, NMAX + 1):
    for r in R[n]:
        for m in range(1, NMAX - n + 1):
            for Q in POS[m]:
                rq = ps.parv(r, {Q: 1})
                if not in_span(R[n + m], rq):
                    bad_id += 1
                rq = ps.seqv(r, {Q: 1})
                if not in_span(R[n + m], rq):
                    bad_id += 1
        t = Counter()
        for P, c in r.items():
            for (a, b), m in ps.delta(P).items():
                for wa, ca in ptr(a).items():
                    for wb, cb in ptr(b).items():
                        t[(wa, wb)] += c * m * ca * cb
        if any(v for v in t.values()):
            bad_coid += 1
say("R22 ideal failures (par and seq with Q, n+m<=5):", bad_id, "; coideal failures:", bad_coid)

# (C) and C-root
for n in range(1, NMAX + 1):
    sp = [P for P in POS[n] if ps.is_sp(P)]
    fo = [P for P in POS[n] if ps.is_forest_rootmax(P)]
    say(f"(C) n={n}: #SP={len(sp)} rank ptr|SP={ps.rank([ptr(P) for P in sp])}; "
        f"#rooted forests={len(fo)} rank ptr={ps.rank([ptr(P) for P in fo])} rank step={ps.rank([step(P) for P in fo])}")

# ladder
for n in range(1, NMAX + 1):
    weak = [P for P in POS[n] if ps.is_weak(P)]
    say(f"ladder n={n}: dim ker Log={len(KER['Log'][n])} (#P-#chains={len(POS[n]) - 1}); "
        f"dim ker St={len(KER['St'][n])} (#P-#weak={len(POS[n]) - len(weak)})")

# ------------------------------------------------------------------ controls
say("\n== controls ==")
eN = ps.eul(N4)
say("C-N (Part I): e(N) #terms =", len(eN), " coeff sum =", sum(eN.values()))
for name, (f, _) in ENC.items():
    v = linv(f, eN)
    say(f"   {name}(e(N)) = {v}")
say("C-anti: e(a||a) =", ps.eul(ps.antichain(2)))
A, B = ps.c_auto()
for name, (f, _) in ENC.items():
    fa, fb = f(A), f(B)
    say(f"C-auto {name}: total A={sum(fa.values())} B={sum(fb.values())} #words A={len(fa)} B={len(fb)} "
        f"only-in-A={len(set(fa) - set(fb))} only-in-B={len(set(fb) - set(fa))} equal={fa == fb}")
say("C-N (Part II): N interval:", ps.is_interval(N4), " N SP:", ps.is_sp(N4), " 2+2 SP:", ps.is_sp(TT), " bowtie SP:", ps.is_sp(bow))


# ------------------------------------------------------------------ Part I (1): Phi = sum_k phi1^{(x)k} Dbar^{k-1}
say("\n== Part I (1) reconstruction Phi(P) = phi1(P) + sum_{Dbar} phi1(P') . Phi(P'') ==")
cat_of = {"Log": lambda u, v: u + v, "St": lambda u, v: u + v,
          "SF/Dyck": lambda u, v: u + v, "ST/ptr": concat}
for name, (f, isprime) in ENC.items():
    p1 = phi1(f, isprime); cat = cat_of[name]; bad = 0
    for n in range(1, NMAX + 1):
        for P in POS[n]:
            rec = Counter(p1(P))
            for (a, b), c in ps.dbar(P).items():
                for u, cu in p1(a).items():
                    for v, cv in f(b).items():
                        rec[cat(u, v)] += c * cu * cv
            if +rec != +Counter(f(P)):
                bad += 1
    say(f"{name}: reconstruction failures n<=5: {bad}")
