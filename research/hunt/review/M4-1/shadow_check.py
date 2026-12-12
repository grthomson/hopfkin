"""M4-1 shadow check: Boolean (relational) split, unlabelled SP posets <= 5 plus controls.
For each target algebra (value-level seqM/parM, fold f), compute
  KerCond:  f P = f Q  =>  Spl P = Spl Q        (Spl P = {(f P|D, f P|D^c) : D downset})
  Laws(canon) on Img (bounded): unit, leaf, bialgebra (par), Loday-Ronco (seq)
and confirm Laws(canon) <=> KerCond on the bounded fragment, and that any law-satisfying split
is forced to equal Spl on folded values (recursion over SP decompositions)."""
import sys, itertools
from math import comb
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

E = ps.EMPTY
LEAF = ps.mk("a")

def decomp(P):
    """one SP decomposition: ('par',A,B) / ('seq',A,B) / 'leaf' / 'nil'"""
    n = ps.size(P)
    if n == 0: return ("nil",)
    if n == 1: return ("leaf",)
    rels = set(P[1])
    # par: connected component of 0 (comparability graph)
    adj = {i: set() for i in range(n)}
    for a, b in rels: adj[a].add(b); adj[b].add(a)
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u] - seen: seen.add(v); st.append(v)
    if len(seen) < n:
        return ("par", ps.restrict(P, seen), ps.restrict(P, set(range(n)) - seen))
    for D in ps.downsets(P):
        if 0 < len(D) < n and all((a, b) in rels for a in D for b in set(range(n)) - D):
            return ("seq", ps.restrict(P, D), ps.restrict(P, set(range(n)) - D))
    raise ValueError("not SP")

def fold(T, P):
    d = decomp(P)
    if d[0] == "nil": return T["unit"]
    if d[0] == "leaf": return T["leaf"]
    f = T["par"] if d[0] == "par" else T["seq"]
    return f(fold(T, d[1]), fold(T, d[2]))

def spl(T, P):
    n = ps.size(P)
    return frozenset((fold(T, ps.restrict(P, D)), fold(T, ps.restrict(P, set(range(n)) - D)))
                     for D in ps.downsets(P))

TARGETS = {
    "iso(free)": dict(unit=E, leaf=LEAF, par=ps.par, seq=ps.seq),
    "size": dict(unit=0, leaf=1, par=lambda x, y: x + y, seq=lambda x, y: x + y),
    "mslog(n,#ext)": dict(unit=(0, 1), leaf=(1, 1),
                          par=lambda x, y: (x[0] + y[0], comb(x[0] + y[0], x[0]) * x[1] * y[1]),
                          seq=lambda x, y: (x[0] + y[0], x[1] * y[1])),
    "(size,height)": dict(unit=(0, 0), leaf=(1, 1), par=lambda x, y: (x[0] + y[0], max(x[1], y[1])),
                          seq=lambda x, y: (x[0] + y[0], x[1] + y[1])),
}

def run(T, Ps, extra_pairs=()):
    vals = {P: fold(T, P) for P in Ps}
    S = {P: spl(T, P) for P in Ps}
    cls = {}
    for P in Ps: cls.setdefault(vals[P], []).append(P)
    bad = [(m, ps_) for m, ps_ in cls.items() if len({S[P] for P in ps_}) > 1]
    canon = {m: frozenset().union(*[S[P] for P in ps_]) for m, ps_ in cls.items()}
    # Laws on canon (bounded: |P|+|Q|<=5)
    lawfail = 0
    par, seq = T["par"], T["seq"]
    for P in Ps:
        for Q in Ps:
            if ps.size(P) + ps.size(Q) > 5: continue
            x, y = vals[P], vals[Q]
            lhs_par = canon[par(x, y)]
            rhs_par = frozenset((par(d1, d2), par(p1, p2)) for (d1, p1) in canon[x] for (d2, p2) in canon[y])
            lhs_seq = canon[seq(x, y)]
            rhs_seq = frozenset([(d, seq(p, y)) for (d, p) in canon[x]] + [(seq(x, d), p) for (d, p) in canon[y]])
            lawfail += (lhs_par != rhs_par) + (lhs_seq != rhs_seq)
    unit_ok = canon[T["unit"]] == {(T["unit"], T["unit"])}
    leaf_ok = canon[T["leaf"]] == {(T["leaf"], T["unit"]), (T["unit"], T["leaf"])}
    ex = []
    for P, Q in extra_pairs:
        ex.append((fold(T, P) == fold(T, Q), spl(T, P) == spl(T, Q)))
    return len(cls), len(bad), lawfail, unit_ok and leaf_ok, ex

def chain(n): return ps.mk("a" * n, [(i, i + 1) for i in range(n - 1)])

if __name__ == "__main__":
    Ps = [P for n in range(6) for P in ps.all_posets(n) if ps.is_sp(P)]
    a2 = chain(2); anti2 = ps.mk("aa")
    cauto = (ps.par(a2, ps.par(a2, a2)), ps.par(a2, ps.seq(anti2, anti2)))
    print("SP posets <=5:", len(Ps), " C-lin chains:", sum(ps.is_chain(P) for P in Ps),
          " C-anti antichains:", sum(ps.is_antichain(P) for P in Ps),
          " non-SP (C-N) excluded:", sum(1 for n in range(6) for P in ps.all_posets(n) if not ps.is_sp(P)))
    for name, T in TARGETS.items():
        ncls, nbad, lawfail, ul, ex = run(T, Ps, [cauto])
        print(f"{name:28s} classes={ncls:3d} KerCond-violating={nbad:3d} "
              f"Laws(canon)-failures={lawfail:4d} unit/leaf={ul} C-auto(fold eq, Spl eq)={ex[0]}")
