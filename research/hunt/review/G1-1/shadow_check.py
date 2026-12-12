"""G1-1 shadow check: every claim of the card, tested as a statement about finite sets
(labellings of a finite strict order into Sigma = {d,a,p} with ok3), no linearity.
Then the only places a bialgebra could enter (Delta^2 reading, antipode at x = -1).
Range: controls + all unlabelled posets with <= 5 elements (88)."""
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

D, A, P = "d", "a", "p"
SIG = (D, A, P)
OK3 = {(D, D), (D, A), (D, P), (A, P), (P, P)}
OK2 = {(D, D), (D, P), (P, P)}


def ok3(u, v): return (u, v) in OK3


def cls(b):
    b = list(b)
    if all(x == D for x in b): return D
    if all(x == P for x in b): return P
    return A


def is_cell(rels, c): return all(ok3(c[i], c[j]) for (i, j) in rels)


def cells(n, rels): return [c for c in itertools.product(SIG, repeat=n) if is_cell(rels, c)]


def poly(cs):
    out = {}
    for c in cs:
        k = c.count(A); out[k] = out.get(k, 0) + 1
    return tuple(out.get(k, 0) for k in range(max(out) + 1)) if out else ()


def padd(*ps_):
    m = max(len(p) for p in ps_); return tuple(sum(p[k] if k < len(p) else 0 for p in ps_) for k in range(m))


def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): out[i + j] += x * y
    return tuple(out)


def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return tuple(p)


def raw(Pk): return ps.size(Pk), set(Pk[1])


ALL = {n: ps.all_posets(n) for n in range(6)}
UNIV = [Q for n in range(1, 6) for Q in ALL[n]]
fails = []

# ---- GL: depends only on Sigma; all labellings g of X, h of Y, |X|,|Y| <= 4
gl = 0
for nx in range(0, 5):
    for ny in range(1, 5):
        for g in itertools.product(SIG, repeat=nx):
            for h in itertools.product(SIG, repeat=ny):
                lhs = all(ok3(x, y) for x in g for y in h)
                if lhs != ok3(cls(g), cls(h)): fails.append(("GL", g, h))
                gl += 1
# R3: Y empty breaks GL
r3 = any(all(ok3(x, y) for x in g for y in ()) != ok3(cls(g), cls(()))
         for g in itertools.product(SIG, repeat=1))
# E
assert all(ok3(D, v) and ok3(v, P) for v in SIG)
# Sigma forced: nonempty {d,p}-labellings, cross-behaviour under ok2 has exactly 3 classes = cls, table = ok3
beh = {}
blocks2 = [b for n in range(1, 4) for b in itertools.product((D, P), repeat=n)]
for g in blocks2:
    key = tuple(all((x, y) in OK2 for x in g for y in h) for h in blocks2) + \
          tuple(all((y, x) in OK2 for x in g for y in h) for h in blocks2)
    beh.setdefault(key, set()).add(cls(g))
forced = len(beh) == 3 and all(len(v) == 1 for v in beh.values())
forced_tab = all(all((x, y) in OK2 for x in g for y in h) == ok3(cls(g), cls(h)) for g in blocks2 for h in blocks2)

# ---- ;  pointwise bijection Cell(P;Q) -> CellND P + Cell Q, P,Q nonempty, |P|+|Q| <= 5
seqn = 0
for n1 in range(1, 5):
    for n2 in range(1, 6 - n1):
        for P1 in ALL[n1]:
            for Q1 in ALL[n2]:
                rels = set(P1[1]) | {(a + n1, b + n1) for (a, b) in Q1[1]} | {(i, n1 + j) for i in range(n1) for j in range(n2)}
                img = []
                for c in cells(n1 + n2, rels):
                    cp, cq = c[:n1], c[n1:]
                    if cls(cp) != D:
                        if cls(cq) != P: fails.append(("seq-right-not-pending", P1, Q1, c))
                        img.append(("L", cp))
                    else:
                        img.append(("R", cq))
                tgt = [("L", c) for c in cells(n1, P1[1]) if cls(c) != D] + [("R", c) for c in cells(n2, Q1[1])]
                if sorted(img) != sorted(tgt) or len(set(img)) != len(img): fails.append(("seq", P1, Q1))
                seqn += 1

# ---- B+: Cell(P;pt) = Cell P + 1 + x (counts +2)
bpn = 0
for Pk in [Q for n in range(1, 5) for Q in ALL[n]]:
    n1 = ps.size(Pk)
    rels = set(Pk[1]) | {(i, n1) for i in range(n1)}
    if trim(poly(cells(n1 + 1, rels))) != trim(padd(poly(cells(n1, Pk[1])), (1, 1))): fails.append(("B+", Pk))
    bpn += 1

# ---- ||
parn = 0
for n1 in range(1, 5):
    for n2 in range(1, 6 - n1):
        for P1 in ALL[n1]:
            for Q1 in ALL[n2]:
                rels = set(P1[1]) | {(a + n1, b + n1) for (a, b) in Q1[1]}
                if trim(poly(cells(n1 + n2, rels))) != trim(pmul(poly(cells(n1, P1[1])), poly(cells(n2, Q1[1])))):
                    fails.append(("par", P1, Q1))
                parn += 1

# ---- o (lex sum): pointwise isCell_lex_iff over ALL Sigma-labellings, blocks nonempty, total <= 5
def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for k in range(1, total - parts + 2):
        for rest in compositions(total - k, parts - 1): yield (k,) + rest

lexn = 0
for m in range(1, 6):
    for Pk in ALL[m]:
        for tot in range(m, 6):
            for sizes in compositions(tot, m):
                for blocks in itertools.product(*[ALL[s] for s in sizes]):
                    off = [sum(sizes[:i]) for i in range(m)]
                    rels = set()
                    for (i, j) in Pk[1]:
                        rels |= {(off[i] + a, off[j] + b) for a in range(sizes[i]) for b in range(sizes[j])}
                    for i in range(m):
                        rels |= {(off[i] + a, off[i] + b) for (a, b) in blocks[i][1]}
                    for c in itertools.product(SIG, repeat=tot):
                        blk = [c[off[i]:off[i] + sizes[i]] for i in range(m)]
                        rhs = all(is_cell(blocks[i][1], blk[i]) for i in range(m)) and is_cell(Pk[1], [cls(b) for b in blk])
                        if is_cell(rels, c) != rhs: fails.append(("lex", Pk, blocks, c))
                    lexn += 1
r3_lex_break = any(is_cell(set(), (x,)) != is_cell({(0, 1)}, [cls((x,)), cls(())]) for x in SIG)  # empty block on top

# ---- growth: Cell(grow S P) = Cell P + {d,a} x Cell(P \ down S), pointwise, all P <= 4, all S subsets
grn = 0
for n1 in range(0, 5):
    for Pk in ALL[n1]:
        rels0 = set(Pk[1])
        for mask in range(1 << n1):
            S = {v for v in range(n1) if mask >> v & 1}
            dS = S | {x for (x, y) in rels0 if y in S}
            rels = rels0 | {(x, n1) for x in dS}
            rest = [v for v in range(n1) if v not in dS]
            idx = {v: i for i, v in enumerate(rest)}
            rrels = {(idx[a], idx[b]) for (a, b) in rels0 if a in idx and b in idx}
            img = []
            for c in cells(n1 + 1, rels):
                if c[n1] == P: img.append(("L", c[:n1]))
                else:
                    if any(c[x] != D for x in dS): fails.append(("grow-downS-not-done", Pk, S, c))
                    img.append(("R", c[n1], tuple(c[v] for v in rest)))
            tgt = [("L", c) for c in cells(n1, rels0)] + [("R", t, c) for t in (D, A) for c in cells(len(rest), rrels)]
            if sorted(img) != sorted(tgt): fails.append(("grow", Pk, S))
            grn += 1
# C-N via growth: wedge 0<1>2, S={2}
wedge = {(0, 1), (2, 1)}
cn = trim(padd(poly(cells(3, wedge)), pmul((1, 1), poly(cells(2, {(0, 1)})))))
cn_direct = trim(poly(cells(4, set(ps.N()[1]))))

# ---- subst: one-a cells <-> Sigma_e Config(conc e), pointwise, all posets <= 5
sbn = 0
for Pk in UNIV:
    n, rels = ps.size(Pk), set(Pk[1])
    img = []
    for c in cells(n, rels):
        if c.count(A) != 1: continue
        e = c.index(A)
        for x in range(n):
            if (x, e) in rels and c[x] != D: fails.append(("subst-down", Pk, c))
            if (e, x) in rels and c[x] != P: fails.append(("subst-up", Pk, c))
        conc = [x for x in range(n) if x != e and (x, e) not in rels and (e, x) not in rels]
        img.append((e, tuple(c[x] for x in conc)))
    tgt = []
    for e in range(n):
        conc = [x for x in range(n) if x != e and (x, e) not in rels and (e, x) not in rels]
        idx = {v: i for i, v in enumerate(conc)}
        cr = {(idx[a], idx[b]) for (a, b) in rels if a in idx and b in idx}
        tgt += [(e, c) for c in cells(len(conc), cr) if A not in c]
    if sorted(img) != sorted(tgt): fails.append(("subst", Pk))
    sbn += 1

# ---- controls
ctrl = {
    "chain3": trim(poly(cells(3, set(ps.chain(3)[1])))),
    "anti3": trim(poly(cells(3, set()))),
    "N": cn_direct, "N via growth": cn,
    "auto A": trim(poly(cells(6, set(ps.c_auto()[0][1])))),
    "auto B": trim(poly(cells(6, set(ps.c_auto()[1][1])))),
}

# ---- where a bialgebra could enter (not on the card): Cell_x = zeta * alpha_x * zeta via Delta^2,
#      alpha_x(Q) = x^|Q| [Q antichain]; both bracketings; and alpha_{-1} = zeta o S.
def alpha(Q): return tuple([0] * ps.size(Q) + [1]) if ps.is_antichain(Q) else (0,)

d2n = 0
for Pk in UNIV:
    left = (0,)
    for (X, Z), m in ps.delta(Pk).items():          # (Delta (x) id) Delta : middle = upper part of X
        for (X1, X2), m2 in ps.delta(X).items():
            left = padd(left, tuple(m * m2 * t for t in alpha(X2)))
    right = (0,)
    for (X, Z), m in ps.delta(Pk).items():          # (id (x) Delta) Delta : middle = lower part of Z
        for (Z1, Z2), m2 in ps.delta(Z).items():
            right = padd(right, tuple(m * m2 * t for t in alpha(Z1)))
    direct = trim(poly(cells(ps.size(Pk), set(Pk[1]))))
    if not (trim(left) == trim(right) == direct): fails.append(("Delta2", Pk))
    zS = sum(ps.antipode(Pk).values())
    mu = (-1) ** ps.size(Pk) if ps.is_antichain(Pk) else 0
    at_m1 = sum(c * (-1) ** k for k, c in enumerate(direct))
    if zS != mu or at_m1 != 1: fails.append(("antipode", Pk, zS, mu, at_m1))
    d2n += 1

print("posets per size:", [len(ALL[n]) for n in range(6)])
print("GL labelling pairs:", gl, "| Y-empty breaks GL:", r3, "| Sigma forced (3 classes, table=ok3):", forced, forced_tab)
print("seq pairs:", seqn, "| B+:", bpn, "| par pairs:", parn, "| lex instances:", lexn, "| grow (P,S):", grn, "| subst:", sbn, "| Delta2/antipode:", d2n)
print("empty block on top breaks o-iff:", r3_lex_break)
print("controls:", ctrl)
print("FAILURES:", len(fails), fails[:5])
