"""S3 check: which growth operators Gamma(P) = sum_{T in J(P)} c(P,T) grow_T(P)
are Hochschild 1-cocycles (Delta Gamma = Gamma (x) 1 + (id (x) Gamma) Delta) or
coderivations (Delta Gamma = (Gamma (x) id + id (x) Gamma) Delta) of the poset
coalgebra Delta(P) = sum_{D in J(P)} P|D (x) P|D^c  (done (x) pending)?

Linear version (coefficients in Q) and Boolean (set-level shadow) version.
Unlabelled posets, iso classes by brute-force canonical form. Sizes small only.
"""
import itertools, sys
from fractions import Fraction

def closure(n, rel):
    r = set(rel)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(r):
            for (c, d) in list(r):
                if b == c and (a, d) not in r:
                    r.add((a, d)); changed = True
    return frozenset(r)

def canon(n, rel):
    best = None
    for perm in itertools.permutations(range(n)):
        t = tuple(sorted((perm[a], perm[b]) for (a, b) in rel))
        if best is None or t < best:
            best = t
    return (n, best)

def all_posets(N):
    """unlabelled posets with <= N elements, as canonical forms"""
    out = {}
    for n in range(N + 1):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = set()
        for bits in range(1 << len(pairs)):
            rel = frozenset(p for k, p in enumerate(pairs) if bits >> k & 1)
            if closure(n, rel) != rel:
                continue
            c = canon(n, rel)
            if c not in seen:
                seen.add(c)
        out[n] = sorted(seen)
    return out

def downsets(n, rel):
    res = []
    for m in range(1 << n):
        ok = all(not (m >> b & 1) or (m >> a & 1) for (a, b) in rel)
        if ok:
            res.append(m)
    return res

def restrict(n, rel, m):
    idx = [i for i in range(n) if m >> i & 1]
    pos = {v: k for k, v in enumerate(idx)}
    r = [(pos[a], pos[b]) for (a, b) in rel if a in pos and b in pos]
    return canon(len(idx), r)

def grow(n, rel, T):
    r = list(rel) + [(i, n) for i in range(n) if T >> i & 1]
    return canon(n + 1, r)

def delta(P):
    n, rel = P
    out = {}
    full = (1 << n) - 1
    for D in downsets(n, rel):
        k = (restrict(n, rel, D), restrict(n, rel, full & ~D))
        out[k] = out.get(k, 0) + 1
    return out

def marked_canon(n, rel, T):
    # iso class of (P, T): encode T as extra relation to a phantom top n
    return grow(n, rel, T)  # grow_T(P) with distinguished new top... not enough:
    # (grow_T(P) can arise from different (P,T)); use explicit pair below instead

def marked_key(n, rel, T):
    best = None
    for perm in itertools.permutations(range(n)):
        t = (tuple(sorted((perm[a], perm[b]) for (a, b) in rel)),
             tuple(sorted(perm[i] for i in range(n) if T >> i & 1)))
        if best is None or t < best:
            best = t
    return (n, best)

def solve_nullspace(rows, nvars):
    """rows: list of dict var->Fraction. returns basis of nullspace as list of dicts."""
    A = [dict(r) for r in rows if r]
    pivots = {}
    reduced = []
    for r in A:
        r = {k: Fraction(v) for k, v in r.items() if v != 0}
        for pv, prow in reduced:
            if pv in r:
                f = r[pv]
                for k, v in prow.items():
                    r[k] = r.get(k, 0) - f * v
                r = {k: v for k, v in r.items() if v != 0}
        if not r:
            continue
        pv = min(r)
        f = r[pv]
        r = {k: v / f for k, v in r.items()}
        new = []
        for qv, qrow in reduced:
            if pv in qrow:
                g = qrow[pv]
                for k, v in r.items():
                    qrow[k] = qrow.get(k, 0) - g * v
                qrow = {k: v for k, v in qrow.items() if v != 0}
            new.append((qv, qrow))
        reduced = new + [(pv, r)]
    pivset = {pv for pv, _ in reduced}
    free = [v for v in range(nvars) if v not in pivset]
    basis = []
    for fv in free:
        sol = {fv: Fraction(1)}
        for pv, prow in reduced:
            val = -prow.get(fv, 0)
            if val != 0:
                sol[pv] = val
        basis.append(sol)
    return basis

def main(N, mode):
    posets = all_posets(N)
    # unknowns: marked classes (P,T), |P| <= N-1
    var = {}
    terms = {}  # P -> list of (varindex, grown poset)
    for n in range(N):
        for P in posets[n]:
            _, rel = P
            lst = []
            for T in downsets(n, rel):
                k = marked_key(n, rel, T)
                if k not in var:
                    var[k] = len(var)
                lst.append((var[k], grow(n, rel, T)))
            terms[P] = lst
    nv = len(var)
    def gamma(P):  # dict grownposet -> dict var -> coeff
        out = {}
        for v, G in terms[P]:
            out.setdefault(G, {})
            out[G][v] = out[G].get(v, 0) + 1
        return out
    EMPTY = (0, ())
    rows = []
    bool_constraints = []
    for n in range(N):
        for P in posets[n]:
            eq = {}  # (L,R) -> dict var -> coeff
            def add(key, coeffs, s):
                d = eq.setdefault(key, {})
                for v, c in coeffs.items():
                    d[v] = d.get(v, 0) + s * c
            # Delta Gamma P
            for G, co in gamma(P).items():
                for (L, R), m in delta(G).items():
                    add((L, R), {v: m * c for v, c in co.items()}, +1)
            # Gamma P (x) 1   (cocycle)  or (Gamma (x) id) Delta P (coderivation)
            if mode == 'cocycle':
                for G, co in gamma(P).items():
                    add((G, EMPTY), co, -1)
            else:
                for (L, R), m in delta(P).items():
                    for G, co in gamma(L).items():
                        add((G, R), {v: m * c for v, c in co.items()}, -1)
            # (id (x) Gamma) Delta P
            for (L, R), m in delta(P).items():
                for G, co in gamma(R).items():
                    add((L, G), {v: m * c for v, c in co.items()}, -1)
            for key, d in eq.items():
                rows.append(d)
    basis = solve_nullspace(rows, nv)
    inv = {i: k for k, i in var.items()}
    print(f"mode={mode} N={N}: unknowns={nv}, solution dim={len(basis)}")
    for b in basis:
        desc = []
        for v, c in sorted(b.items()):
            n, (rel, T) = inv[v]
            full = tuple(range(n))
            tag = 'T=P' if T == full else ('T=0' if T == () else f'T={T}')
            desc.append(f"{c}*[n={n},rel={rel},{tag}]")
        print('  ', ' + '.join(desc[:12]), '...' if len(desc) > 12 else '')
    return var, terms, gamma

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for mode in ('cocycle', 'coderivation'):
        main(N, mode)
