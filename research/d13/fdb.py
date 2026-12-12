"""Δ13 exploration: Faà di Bruno. Exact checks.

F1: on chains, δ(C_n) = Σ_∼ C_n/∼ ⊗ C_n|∼ (S1-1 groupings) vs the Faà di Bruno coproduct, i.e. the
    dual of series composition: (f∘g)_n = Σ_k f_k Σ_{n1+..+nk=n} g_{n1}..g_{nk}. Up to n = 6.
F2: cells of P vs Σ over cells c̄ of P/∼ of Π_{K active in c̄} (#cells(P|K) − 2), for posets ≤ 5 and
    admissible groupings; failures with witnesses; tested against "all classes are modules" and
    against S1(C) (failures already at checkpoints = cells with no active position).
F3: antipodes on chains, to n = 6:
    (a) S1-1(B)'s formula S(P) = Σ_∼ (−1)^{#classes} P|∼ (the antipode of the checkpoint coproduct Δ)
        vs multiplicative inversion of H(x) = 1 + Σ C_n x^n;
    (b) δ's own antipode (Hopf after setting C_1 = 1, C_1 being group-like) vs compositional
        (Lagrange) inversion of g(x) = x + Σ_{n≥2} C_n x^n.
"""
import sys, itertools
from collections import Counter
from fractions import Fraction
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lines/S1")
import s1_check as s1

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6


def chain(n):
    return (n, s1.close(n, {(i, i + 1) for i in range(n - 1)}))


def chain_len(P):
    """length if P is a chain (every pair comparable), else None"""
    n, rel = P
    ok = all((i, j) in rel or (j, i) in rel for i in range(n) for j in range(i + 1, n))
    return n if ok else None


def mono(xs):
    return tuple(sorted(xs))


# ---------------------------------------------------------------- F1

def delta_chain(n):
    """δ(C_n) as {(k, sorted chunk sizes): multiplicity}, asserting the left factor is a chain"""
    out = Counter()
    for blocks, Q in s1.adm(chain(n)):
        k = chain_len(Q)
        assert k == len(blocks)
        out[(k, mono(len(b) for b in blocks))] += 1
    return out


def fdb(n):
    """Faà di Bruno: coefficient of f_k Π g_{n_i} in (f∘g)_n, counted via compositions"""
    out = Counter()
    for k in range(1, n + 1):
        for cuts in itertools.combinations(range(1, n), k - 1):
            parts = [b - a for a, b in zip((0,) + cuts, cuts + (n,))]
            out[(k, mono(parts))] += 1
    return out


def series_compose(n):
    """(f∘g)_n by multiplying series: f = Σ f_k x^k, g = Σ g_j x^j (j ≥ 1), coefficients symbolic"""
    # a polynomial in g's is a Counter over sorted tuples of indices; a series is a list of those
    g = [Counter()] + [Counter({(j,): 1}) for j in range(1, n + 1)]
    def mul(s, t):
        r = [Counter() for _ in range(n + 1)]
        for i in range(n + 1):
            for j in range(n + 1 - i):
                for a, ca in s[i].items():
                    for b, cb in t[j].items():
                        r[i + j][mono(a + b)] += ca * cb
        return r
    out = Counter()
    gk = [Counter({(): 1})] + [Counter() for _ in range(n)]
    for k in range(1, n + 1):
        gk = mul(gk, g)
        for m, c in gk[n].items():
            out[(k, m)] += c
    return out


def f1():
    print("F1: δ on chains vs Faà di Bruno (coefficient of C_k ⊗ Π C_{n_i})")
    for n in range(1, N + 1):
        d, f, s = delta_chain(n), fdb(n), series_compose(n)
        print(f"  n={n}: terms {len(d)}, δ = FdB(compositions) {d == f}, = (f∘g)_n {d == s}")


# ---------------------------------------------------------------- F2

def cells(P):
    n, rel = P
    out = []
    for c in itertools.product("dap", repeat=n):
        if all(c[i] == "d" for (i, j) in rel if c[j] != "p"):
            out.append(c)
    return out


def ncells(P):
    return len(cells(P))


def chunk_status(c, b):
    st = {c[x] for x in b}
    if st == {"d"}:
        return "d"
    if st == {"p"}:
        return "p"
    return "a"


def f2():
    print("F2: Cell(P) ≅ Σ_{c̄ ∈ Cell(P/∼)} Π_{K active} (Cell(P|K) − {all p, all d})")
    tot = bad = bad_ckpt = mod_pred = 0
    witnesses = []
    for n in range(1, 6):
        for P in s1.all_posets(n):
            for blocks, Q in s1.adm(P):
                tot += 1
                cs = cells(P)
                qcells = set(cells(Q))
                rhs = sum(
                    eval("*".join(["1"] + [str(ncells(s1.restrict(P, blocks[i])) - 2)
                                           for i in range(len(blocks)) if cq[i] == "a"]))
                    for cq in qcells)
                fails = [c for c in cs if tuple(chunk_status(c, b) for b in blocks) not in qcells]
                ok = not fails and rhs == len(cs)
                modular = all(s1.is_module(P, b) for b in blocks)
                if ok == modular:
                    mod_pred += 1
                if not ok:
                    bad += 1
                    if any("a" not in c for c in fails):
                        bad_ckpt += 1
                    if len(witnesses) < 3:
                        witnesses.append((sorted(P[1]), blocks, fails[0] if fails else None, len(cs), rhs))
    print(f"  (P, ∼) pairs, |P| ≤ 5: {tot}; bijection fails on {bad}; "
          f"of these, failing already at a checkpoint (no active): {bad_ckpt}")
    print(f"  'bijection holds ⇔ every class is a module' correct on {mod_pred}/{tot}")
    for w in witnesses:
        print(f"  witness: P {w[0]}, classes {w[1]}, cell {w[2]} (chunk statuses not a cell of P/∼); "
              f"#Cell P {w[3]} vs formula {w[4]}")


# ---------------------------------------------------------------- F3

def poly_mul(a, b):
    r = Counter()
    for x, cx in a.items():
        for y, cy in b.items():
            r[mono(x + y)] += cx * cy
    return Counter({k: v for k, v in r.items() if v})


def f3():
    print("F3: antipodes on chains")
    # (a) S1-1(B) on chains vs 1/H(x); monomials are sorted tuples of chain lengths
    inv = [Counter({(): 1})]
    for n in range(1, N + 1):
        acc = Counter()
        for j in range(1, n + 1):
            for m, c in inv[n - j].items():
                acc[mono(m + (j,))] -= c
        inv.append(Counter({k: v for k, v in acc.items() if v}))
    ok_a = []
    for n in range(1, N + 1):
        form = Counter()
        for blocks, Q in s1.adm(chain(n)):
            form[mono(len(b) for b in blocks)] += (-1) ** len(blocks)
        ok_a.append(Counter({k: v for k, v in form.items() if v}) == inv[n])
    print(f"  (a) S1-1(B) formula on C_n = [x^n] 1/(1 + Σ C_j x^j), n = 1..{N}: {ok_a}")
    # (b) δ's antipode with C_1 = 1: S(C_1) = 1; for n ≥ 2, Σ_k S(C_k) · [right factor] = 0
    #     (m(S ⊗ id)δ = ηε); monomials drop the index 1.
    def drop1(m):
        return tuple(x for x in m if x != 1)
    D = {n: delta_chain(n) for n in range(1, N + 1)}
    S = {1: Counter({(): 1})}
    for n in range(2, N + 1):
        acc = Counter()
        for (k, m), c in D[n].items():
            if k == n:
                continue  # the k = n term is S(C_n) · C_1^n = S(C_n)
            for sm, sc in S[k].items():
                acc[mono(sm + drop1(m))] -= c * sc
        S[n] = Counter({k: v for k, v in acc.items() if v})
    # Lagrange: compositional inverse h of g(x) = x + Σ_{n≥2} a_n x^n, solved order by order
    # from g(h(x)) = x; h_1 = 1.
    def ser_mul(s, t):
        r = [Counter() for _ in range(N + 1)]
        for i in range(N + 1):
            for j in range(N + 1 - i):
                for x, cx in s[i].items():
                    for y, cy in t[j].items():
                        r[i + j][mono(x + y)] += cx * cy
        return r
    h = [Counter(), Counter({(): 1})] + [Counter() for _ in range(N - 1)]
    for n in range(2, N + 1):
        # coefficient of x^n in g(h) with h_n unknown (=0 now) must equal −h_n
        hp = h[:n] + [Counter() for _ in range(N + 1 - n)]
        tot = Counter(hp[n])
        pw = hp
        for j in range(2, n + 1):
            pw = ser_mul(pw, hp) if j > 1 else hp
            for m, c in pw[n].items():
                tot[mono(m + (j,))] += c
        h[n] = Counter({k: -v for k, v in tot.items() if v})
    ok_l = [S[n] == h[n] for n in range(2, N + 1)]
    ok_r = None
    print(f"  (b) δ's antipode (C_1 = 1) = Lagrange inverse coefficients, n = 2..{N}: {ok_l}")
    print(f"      e.g. S(C_3) = {dict(S[3])}, S(C_4) = {dict(S[4])}")


if __name__ == "__main__":
    f1()
    f2()
    f3()
