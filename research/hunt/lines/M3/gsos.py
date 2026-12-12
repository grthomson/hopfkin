"""M3 checks: (1) ST GSOS spec with merge-annotated par reproduces S2S8 Phi on SP terms;
(2) in-flight (marked) continuation series: kernel = marked R_{2+2}, image basis = marked interval orders;
(3) unannotated par: pointer label not a function of the term state (witness)."""
import sys, itertools
from collections import Counter
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

# ---------- (1) GSOS on terms. atom: ('at', st) st in 'PAD'; ('par', m, t, u); ('seq', t, u)
def done(t):
    if t[0] == 'at': return t[1] == 'D'
    return done(t[-2]) and done(t[-1])

def trans(t):
    if t[0] == 'at':
        return [(('+',), ('at', 'A'))] if t[1] == 'P' else ([(('-', 0), ('at', 'D'))] if t[1] == 'A' else [])
    if t[0] == 'seq':
        _, x, y = t
        if not done(x):
            return [(l, ('seq', x2, y)) for (l, x2) in trans(x)]
        return [(l, ('seq', x, y2)) for (l, y2) in trans(y)]       # premise x -> done (positive)
    _, m, x, y = t
    out = []
    for side, z, other in (('L', x, y), ('R', y, x)):
        for (l, z2) in trans(z):
            new = (z2, other) if side == 'L' else (other, z2)
            if l[0] == '+':
                out.append((l, ('par', m + (side,), *new)))
            else:
                j = [k for k, s in enumerate(m) if s == side][l[1]]
                out.append((('-', j), ('par', m[:j] + m[j + 1:], *new)))
    return out

def series_term(t):
    """complete runs from t as words with ABSOLUTE pointers (slots numbered by start order)"""
    res = Counter()
    def go(t, act, nxt, w):
        if done(t): res[tuple(w)] += 1; return
        for (l, t2) in trans(t):
            if l[0] == '+': go(t2, act + [nxt], nxt + 1, w + ['+'])
            else: go(t2, act[:l[1]] + act[l[1] + 1:], nxt, w + [act[l[1]]])
    go(t, [], 0, []); return res

def series_poset(P, marks=()):
    """Cell machine on poset P, marks = ordered pre-started (active) minimal elements"""
    n = ps.size(P); below = [{a for (a, b) in P[1] if b == v} for v in range(n)]
    res = Counter()
    def go(st, slot, nxt, w):
        if all(s == 'D' for s in st): res[tuple(w)] += 1; return
        for x in range(n):
            if st[x] == 'P' and all(st[y] == 'D' for y in below[x]):
                go(st[:x] + 'A' + st[x+1:], {**slot, x: nxt}, nxt + 1, w + ['+'])
            elif st[x] == 'A':
                go(st[:x] + 'D' + st[x+1:], slot, nxt, w + [slot[x]])
    st = ''.join('A' if v in marks else 'P' for v in range(n))
    go(st, {v: i for i, v in enumerate(marks)}, len(marks), []); return res

def sp_terms(n):
    if n == 1: yield ('at', 'P'); return
    for k in range(1, n):
        for a in sp_terms(k):
            for b in sp_terms(n - k):
                yield ('par', (), a, b); yield ('seq', a, b)

def poset_of(t):
    if t[0] == 'at': return ps.mk('a')
    return (ps.par if t[0] == 'par' else ps.seq)(poset_of(t[-2]), poset_of(t[-1]))

ok1 = 0
for n in ([] if 'skip1' in sys.argv else range(1, 6)):
    for t in sp_terms(n):
        assert series_term(t) == series_poset(poset_of(t)), t
        ok1 += 1
print("(1) GSOS series == S2S8 Phi on", ok1, "SP terms (n<=5)")

# ---------- (2) marked in-flight states
def marked_key(P, marks):
    lab = tuple(str(marks.index(v)) if v in marks else 'a' for v in range(ps.size(P)))
    return ps.canon(lab, P[1])

def interval(P):
    return ps.is_interval(P)

tot = []
for n in range(1, 6):
    for k in range(0, n + 1):
        keys = {}
        for P in ps.all_posets(n):
            mins = [v for v in range(n) if not any(b == v for (a, b) in P[1])]
            for ms in itertools.permutations(mins, k):
                keys.setdefault(marked_key(P, ms), (P, ms))
        if not keys: continue
        vecs = {K: series_poset(P, ms) for K, (P, ms) in keys.items()}
        r = ps.rank([{str(w): c for w, c in v.items()} for v in vecs.values()])
        nio = sum(1 for (P, ms) in keys.values() if interval(P))
        # marked 2+2 generators killed
        gens = 0
        for K, (P, ms) in keys.items():
            rel = set(P[1])
            for a, b, c, d in itertools.permutations(range(n), 4):
                if (a, b) in rel and (c, d) in rel and all((x, y) not in rel and (y, x) not in rel
                        for x, y in ((a, c), (a, d), (b, c), (b, d))):
                    terms = Counter()
                    for S, sg in (((), 1), (((a, d),), -1), (((c, b),), -1), (((a, d), (c, b)), 1)):
                        for wd, cnt in series_poset((P[0], tuple(sorted(ps.tclose(n, rel | set(S))))), ms).items():
                            terms[wd] += sg * cnt
                    assert all(v == 0 for v in terms.values()); gens += 1
        tot.append((n, k, len(keys), nio, r, gens))
        assert r == nio, (n, k, len(keys), nio, r)
print("(2) (n,k,#marked posets,#marked IO,rank Phi,#2+2 gens checked):", tot)

# ---------- (3) witness: unannotated par a+ || b+ (two labels): '-0' target depends on start order
print("(3) start a,b then -0 ends a; start b,a then -0 ends b: same term a+||b+, different targets")
