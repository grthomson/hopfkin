"""G1-1 counterexample review: brute-force checks of GL and the derived cell laws.

Sigma = {d, a, p}; ok3(u, v) = (u == d) or (v == p)  (Classifier.lean ok3).
cls(b) = d if all d (vacuously for empty), else p if all p, else a   (Comp.lean cls).
Range: all unlabelled posets with <= 5 elements (ps.all_posets), plus the named controls.
"""
import sys, itertools
from collections import Counter
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

D, A, P = "d", "a", "p"
SIG = (D, A, P)
ok3 = lambda u, v: u == D or v == P
fails = []


def cls(vals):
    vals = list(vals)
    if all(v == D for v in vals):
        return D
    if all(v == P for v in vals):
        return P
    return A


def lt_of(Q):
    return set(Q[1])


def is_cell(n, lt, c):
    return all(ok3(c[x], c[y]) for (x, y) in lt)


def cells(n, lt):
    return [c for c in itertools.product(SIG, repeat=n) if is_cell(n, lt, c)]


def poly(cs):
    """graded count by number of a's, as a tuple of coefficients"""
    k = Counter(c.count(A) for c in cs)
    m = max(k) if k else -1
    return tuple(k.get(i, 0) for i in range(m + 1))


def padd(*ps_):
    m = max((len(p) for p in ps_), default=0)
    return tuple(sum(p[i] if i < len(p) else 0 for p in ps_) for i in range(m))


def pmul(p, q):
    if not p or not q:
        return ()
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return tuple(r)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def sub_order(lt, sub):
    sub = sorted(sub)
    idx = {v: i for i, v in enumerate(sub)}
    return len(sub), {(idx[a], idx[b]) for (a, b) in lt if a in idx and b in idx}


ALL = {n: ps.all_posets(n) for n in range(6)}
print("poset counts n=0..5:", [len(ALL[n]) for n in range(6)])

# ---------------------------------------------------------------- 1. GL on every complete pair
gl_cases = 0
for n in range(6):
    for Q in ALL[n]:
        lt = lt_of(Q)
        for assign in itertools.product((0, 1, 2), repeat=n):  # 0 = outside, 1 = X, 2 = Y
            X = [v for v in range(n) if assign[v] == 1]
            Y = [v for v in range(n) if assign[v] == 2]
            if not all((x, y) in lt for x in X for y in Y):
                continue
            for g in itertools.product(SIG, repeat=len(X)):
                for h in itertools.product(SIG, repeat=len(Y)):
                    lhs = all(ok3(u, v) for u in g for v in h)
                    rhs = ok3(cls(g), cls(h))
                    gl_cases += 1
                    if Y and lhs != rhs:
                        fails.append(("GL", Q, X, Y, g, h))
                    if not Y and X and lhs != rhs:
                        pass  # Y empty: excluded by hypothesis; counted below
print("GL checked (Y nonempty and empty) labelling instances:", gl_cases)
# Y empty is a genuine failure (hypothesis is needed): X = {pt}, g = a
assert all(ok3(u, v) for u in (A,) for v in ()) and not ok3(cls((A,)), cls(()))

# ---------------------------------------------------------------- 2. growth law (cell level)
# every instance grow S P with |grow| <= 5 is (Q, t) with t maximal in Q, P = Q - t, down(S) = preds(t)
grow_inst = 0
for n in range(1, 6):
    for Q in ALL[n]:
        lt = lt_of(Q)
        for t in range(n):
            if any(a == t for (a, b) in lt):
                continue  # t not maximal
            rest = [v for v in range(n) if v != t]
            dS = {a for (a, b) in lt if b == t}
            if any((a, b) in lt for b in dS for a in rest if a not in dS):
                fails.append(("preds not downset", Q, t))
            m, ltP = sub_order(lt, rest)
            m2, ltR = sub_order(lt, [v for v in rest if v not in dS])
            cQ = cells(n, lt)
            lhs = poly(cQ)
            rhs = trim(padd(poly(cells(m, ltP)), pmul((1, 1), poly(cells(m2, ltR)))))
            grow_inst += 1
            if trim(lhs) != rhs:
                fails.append(("growth count", Q, t, lhs, rhs))
            # explicit bijection: c -> (inl c|P) if c(t)=p else (inr (c(t), c|P-downS)), with downS forced d
            img = set()
            for c in cQ:
                if c[t] == P:
                    key = ("L", tuple(c[v] for v in rest))
                else:
                    if any(c[v] != D for v in dS):
                        fails.append(("growth: downS not done", Q, t, c))
                    key = ("R", c[t], tuple(c[v] for v in rest if v not in dS))
                img.add(key)
            target = {("L", c) for c in cells(m, ltP)} | {("R", s, c) for s in (D, A) for c in cells(m2, ltR)}
            if img != target or len(img) != len(cQ):
                fails.append(("growth bijection", Q, t))
            # a = 0 grade is configGrow
            cfg = lambda cs: sum(1 for c in cs if A not in c)
            if cfg(cQ) != cfg(cells(m, ltP)) + cfg(cells(m2, ltR)):
                fails.append(("configGrow grade", Q, t))
print("growth instances (Q, maximal t), |Q|<=5:", grow_inst)

# ---------------------------------------------------------------- 3. ; and || laws
seq_inst = 0
for n1 in range(6):
    for n2 in range(6 - n1):
        for P1 in ALL[n1]:
            for P2 in ALL[n2]:
                S = ps.seq(P1, P2); Par = ps.par(P1, P2)
                cS = cells(n1 + n2, lt_of(S)); c1 = cells(n1, lt_of(P1)); c2 = cells(n2, lt_of(P2))
                nd = [c for c in c1 if any(v != D for v in c)]
                if trim(poly(cS)) != trim(padd(poly(nd), poly(c2))):
                    fails.append(("seq count", P1, P2))
                # middle term: sum over allowed (u,v) of Cell_u P x Cell_v Q
                mid = sum(sum(1 for c in c1 if cls(c) == u) * sum(1 for c in c2 if cls(c) == v)
                          for u in SIG for v in SIG if ok3(u, v))
                if n2 > 0 and mid != len(cS):
                    fails.append(("seq GL-sum", P1, P2))
                if trim(poly(cells(n1 + n2, lt_of(Par)))) != trim(pmul(poly(c1), poly(c2))):
                    fails.append(("par", P1, P2))
                seq_inst += 1
print("; and || instances |P|+|Q|<=5 (incl. empty):", seq_inst)
# the middle term with Q empty (excluded by 'Y nonempty'):
c_pt = cells(1, set())
print("Q empty, P = point: |Cell(P;0)| =", len(c_pt), " GL-sum gives",
      sum(sum(1 for c in c_pt if cls(c) == u) * (1 if v == D else 0) for u in SIG for v in SIG if ok3(u, v)))

# ---------------------------------------------------------------- 4. composition (lex sum), nonempty blocks
def lex(skel, blocks):
    """skel: poset key; blocks: list of poset keys, one per skeleton vertex"""
    off, o = [], 0
    for B in blocks:
        off.append(o); o += ps.size(B)
    lt = set()
    for (i, j) in skel[1]:
        for x in range(ps.size(blocks[i])):
            for y in range(ps.size(blocks[j])):
                lt.add((off[i] + x, off[j] + y))
    for i, B in enumerate(blocks):
        for (x, y) in B[1]:
            lt.add((off[i] + x, off[i] + y))
    return o, lt, off


lex_inst = 0
for k in range(1, 6):
    for skel in ALL[k]:
        for sizes in itertools.product(range(1, 6), repeat=k):
            if sum(sizes) > 5:
                continue
            for blocks in itertools.product(*[ALL[s] for s in sizes]):
                n, lt, off = lex(skel, blocks)
                for c in itertools.product(SIG, repeat=n):
                    bl = [c[off[i]:off[i] + sizes[i]] for i in range(k)]
                    rhs = all(is_cell(sizes[i], lt_of(blocks[i]), bl[i]) for i in range(k)) and \
                        is_cell(k, lt_of(skel), [cls(b) for b in bl])
                    if is_cell(n, lt, c) != rhs:
                        fails.append(("lex", skel, blocks, c))
                    lex_inst += 1
print("lex-sum labelling instances (nonempty blocks, total <= 5):", lex_inst)
# R3 control: chain3 skeleton, middle block empty, labelling X=a, Y=p is a cell of X<Y but classes (a,d,p) are not
assert is_cell(2, {(0, 1)}, (A, P)) and not is_cell(3, {(0, 1), (1, 2), (0, 2)}, (A, cls(()), P))

# ---------------------------------------------------------------- 5. subst: one-active cells = sum_e Config(conc e)
sub_inst = 0
for n in range(1, 6):
    for Q in ALL[n]:
        lt = lt_of(Q)
        one = [c for c in cells(n, lt) if c.count(A) == 1]
        tot = 0
        for e in range(n):
            conc = [v for v in range(n) if v != e and (v, e) not in lt and (e, v) not in lt]
            m, lc = sub_order(lt, conc)
            tot += sum(1 for c in cells(m, lc) if A not in c)
            for c in one:
                if c[e] == A:
                    if any(c[v] != D for v in range(n) if (v, e) in lt) or \
                       any(c[v] != P for v in range(n) if (e, v) in lt):
                        fails.append(("subst past/future", Q, e, c))
        if tot != len(one):
            fails.append(("subst count", Q))
        sub_inst += 1
print("subst posets:", sub_inst)

# ---------------------------------------------------------------- 6. 'Sigma is forced'
# classes of nonempty configurations on complete pairs induce exactly ok3; flatten-class = class-of-classes
ind = {}
for nx in range(1, 4):
    for ny in range(1, 4):
        for g in itertools.product((D, P), repeat=nx):
            for h in itertools.product((D, P), repeat=ny):
                key = (cls(g), cls(h)); val = all(ok3(u, v) for u in g for v in h)
                if ind.setdefault(key, val) != val:
                    fails.append(("forced: not well defined", key))
if ind != {(u, v): ok3(u, v) for u in SIG for v in SIG}:
    fails.append(("forced: relation", ind))
for k in range(1, 4):
    for sizes in itertools.product(range(1, 3), repeat=k):
        for c in itertools.product(SIG, repeat=sum(sizes)):
            o, bl = 0, []
            for s in sizes:
                bl.append(c[o:o + s]); o += s
            if cls(c) != cls([cls(b) for b in bl]):
                fails.append(("cls flatten", sizes, c))

# ---------------------------------------------------------------- 7. controls, directly
def cpoly(Q):
    return trim(poly(cells(ps.size(Q), lt_of(Q))))

print("C-lin chain3:", cpoly(ps.chain(3)), " C-anti anti3:", cpoly(ps.antichain(3)))
NN = ps.N()
wedge = ps.mk("aaa", [(0, 1), (2, 1)])
print("C-N: Cell(N) =", cpoly(NN), " wedge:", cpoly(wedge), " chain2:", cpoly(ps.chain(2)),
      " formula:", trim(padd(cpoly(wedge), pmul((1, 1), cpoly(ps.chain(2))))))
print("C-N: N == grow {2} wedge:", ps.mk("aaaa", [(0, 1), (2, 1), (2, 3)]) == NN)
print("C-N configs:", sum(1 for c in cells(4, lt_of(NN)) if A not in c))
# N lex-prime: no nontrivial module
def modules(n, lt):
    out = []
    for r in range(2, n):
        for M in itertools.combinations(range(n), r):
            Ms = set(M)
            if all(len({((m, z) in lt, (z, m) in lt) for m in M}) == 1 for z in range(n) if z not in Ms):
                out.append(M)
    return out
print("C-N: nontrivial modules of N:", modules(4, lt_of(NN)))
Aa, Bb = ps.c_auto()
print("C-auto: A", cpoly(Aa), " B", cpoly(Bb))
print("C-root: Cell(B+P) = Cell P + 2 for all |P|<=4:",
      all(len(cells(ps.size(ps.seq(Q, ps.chain(1))), lt_of(ps.seq(Q, ps.chain(1))))) ==
          len(cells(ps.size(Q), lt_of(Q))) + 2 for n in range(5) for Q in ALL[n]))

print("FAILURES:", len(fails))
for f in fails[:20]:
    print(f)
