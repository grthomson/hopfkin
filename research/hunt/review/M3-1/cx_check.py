"""M3-1 item 2 bounded check: marked posets n<=5, all k. Brute-force machine runs vs ext_o,
kernel = span(marked 2+2 relations), rank = #marked interval orders. Plus C-N, C-auto."""
import sys, itertools
from functools import lru_cache
from collections import defaultdict
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

U = 'u'  # unmarked label; marked i -> str(i)


def marks(P):
    m = {int(l): v for v, l in enumerate(P[0]) if l != U}
    return [m[i] for i in range(len(m))]


def marked_posets(n):
    out = set()
    for P in ps.all_posets(n):
        s = set(P[1])
        mins = [v for v in range(n) if not any((a, v) in s for a in range(n))]
        for k in range(len(mins) + 1):
            for o in itertools.permutations(mins, k):
                lab = [U] * n
                for i, v in enumerate(o):
                    lab[v] = str(i)
                out.add(ps.canon(tuple(lab), P[1]))
    return sorted(out)


def runs(P):
    """continuation series by brute-force machine: word -> #runs. Marked o_i pre-opened as slot i."""
    n = ps.size(P); s = set(P[1]); o = marks(P); k = len(o)
    preds = [[a for a in range(n) if (a, v) in s] for v in range(n)]
    st0 = [0] * n; sl0 = [-1] * n
    for i, v in enumerate(o):
        st0[v] = 1; sl0[v] = i

    @lru_cache(maxsize=None)
    def go(st, sl, nxt):
        if all(x == 2 for x in st):
            return {(): 1}
        out = defaultdict(int)
        for x in range(n):
            if st[x] == 0 and all(st[y] == 2 for y in preds[x]):
                st2 = list(st); st2[x] = 1; sl2 = list(sl); sl2[x] = nxt
                for w, c in go(tuple(st2), tuple(sl2), nxt + 1).items():
                    out[(-1,) + w] += c
            elif st[x] == 1:
                st2 = list(st); st2[x] = 2
                for w, c in go(tuple(st2), sl, nxt).items():
                    out[(sl[x],) + w] += c
        return dict(out)
    return go(tuple(st0), tuple(sl0), k)


def I_w(w, k, n):
    s = {i: -k + i - 1 for i in range(k)}; e = {}; nxt = k
    for pos, x in enumerate(w):
        if x == -1:
            s[nxt] = pos; nxt += 1
        else:
            e[x] = pos
    assert nxt == n and len(e) == n
    return {(a, b) for a in range(n) for b in range(n) if e[a] < s[b]}


def ext_o(P, w):
    n = ps.size(P); o = marks(P); k = len(o); I = I_w(w, k, n)
    rest = [v for v in range(n) if v not in o]
    cnt = 0
    for perm in itertools.permutations(range(k, n)):
        g = {v: i for i, v in enumerate(o)}
        g.update(dict(zip(rest, perm)))
        if all((g[a], g[b]) in I for (a, b) in P[1]):
            cnt += 1
    return cnt


def gens(P):
    """marked 2+2 relations of P (all induced 2+2's), as V-vectors"""
    n = ps.size(P); s = set(P[1]); out = []
    for a, b, c, d in itertools.permutations(range(n), 4):
        q = [a, b, c, d]
        rel = {(i, j) for i in range(4) for j in range(4) if (q[i], q[j]) in s}
        if rel != {(0, 1), (2, 3)}:
            continue
        terms = {}
        for extra, sg in (((), 1), (((a, d),), -1), (((c, b),), -1), (((a, d), (c, b)), 1)):
            Q = ps.mk(P[0], tuple(s) + extra)
            qs = set(Q[1])
            for v in marks(Q):  # marks stay minimal
                assert not any((x, v) in qs for x in range(n)), (P, extra)
            terms = ps.vadd(terms, {Q: sg})
        out.append(terms)
    return out


report = []
ok = True
for n in range(0, 6):
    MP = marked_posets(n)
    byk = defaultdict(list)
    for P in MP:
        byk[len(marks(P))].append(P)
    for k in sorted(byk):
        Ps = byk[k]
        phi = {P: runs(P) for P in Ps}
        words = set().union(*[set(v) for v in phi.values()])
        # (i) coefficient formula on the union of supports (zeros included)
        for P in Ps:
            for w in words:
                if phi[P].get(w, 0) != ext_o(P, w):
                    ok = False; print("COEFF FAIL", P, w)
        img = lambda v: ps.lin(lambda Q: phi[Q], v)
        G = [g for P in Ps for g in gens(P)]
        for g in G:
            if img(g):
                ok = False; print("GEN NOT KILLED", g)
        rphi = ps.rank([phi[P] for P in Ps])
        IO = [P for P in Ps if ps.is_interval(P)]
        rio = ps.rank([phi[P] for P in IO])
        rg = ps.rank(G)
        line = (n, k, len(Ps), len(IO), rphi, rio, len(G), rg, len(Ps) - rphi)
        report.append(line)
        if not (rphi == len(IO) == rio and rg == len(Ps) - rphi):
            ok = False; print("RANK FAIL", line)

print("n k #MP #MIO rankPhi rankPhi|MIO #gens rank(gens) dimker")
for l in report:
    print(*l)

# C-N: N with every admissible marking is a marked interval order
Nk = [P for P in marked_posets(4) if ps.canon(tuple(U * 4), P[1]) == ps.N() and True]
print("C-N markings of N:", len(Nk), "all interval:", all(ps.is_interval(P) for P in Nk))
# C-N: kernel at n=4 per k: generators listed
for P in marked_posets(4):
    G = gens(P)
    if G:
        print("n=4 k=%d 2+2 marking %s: raw gens %d, rank %d" % (len(marks(P)), P[0], len(G), ps.rank(G)))

# C-auto at k=0
A = ps.par(ps.par(ps.chain(2), ps.chain(2)), ps.chain(2))
B = ps.par(ps.chain(2), ps.seq(ps.antichain(2), ps.antichain(2)))
A = ps.canon(tuple(U * 6), A[1]); B = ps.canon(tuple(U * 6), B[1])
fa, fb = runs(A), runs(B)
chainw = tuple(x for i in range(6) for x in (-1, i))
print("C-auto linext:", fa.get(chainw), fb.get(chainw), "Phi differ:", fa != fb,
      "total runs:", sum(fa.values()), sum(fb.values()))
print("ALL OK" if ok else "FAILURES")
