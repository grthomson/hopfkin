"""M2 check: bosonic (counted words) vs set-level logs vs relational resumability."""
import sys; sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
from collections import Counter, defaultdict

def phiN(P):   # counted label words of linear extensions (bosonic Fock image of Lin, over N)
    return frozenset(ps.linear_extensions(P).items())
def phiB(P):   # Boolean shadow: set of words (LogsFail semantics)
    return frozenset(w for w, _ in phiN(P))
def spl(P, phi):  # P17 relational split set
    n = ps.size(P)
    return frozenset((phi(ps.restrict(P, D)), phi(ps.restrict(P, set(range(n)) - D))) for D in ps.downsets(P))
def autoconc(P):
    n = ps.size(P); r = set(P[1])
    return any(P[0][i] == P[0][j] and (i, j) not in r and (j, i) not in r for i in range(n) for j in range(i+1, n))

def coalg_ok(P):  # Delta_deconc(phiN P) == sum_D phiN(P|D) (x) phiN(P|D^c)
    lhs = Counter(); rhs = Counter()
    for w, c in phiN(P):
        for k in range(len(w)+1): lhs[(w[:k], w[k:])] += c
    n = ps.size(P)
    for D in ps.downsets(P):
        for u, a in phiN(ps.restrict(P, D)):
            for v, b in phiN(ps.restrict(P, set(range(n)) - D)): rhs[(u, v)] += a*b
    return lhs == rhs

def report(name, posets, only_sp=False):
    for phi, tag in ((phiN, 'N'), (phiB, 'Bool')):
        cls = defaultdict(list)
        for P in posets: cls[(len(P[0]), phi(P))].append(P)
        coll = [c for c in cls.values() if len(c) > 1]
        bad = [c for c in coll if len({spl(P, phi) for P in c}) > 1]
        print(f"{name} {tag}: classes={len(posets)} collisions={len(coll)} nonresumable={len(bad)}",
              ("ex=" + str(bad[0][:2])) if bad else "")

if __name__ == "__main__":
    one = [P for n in range(1, 6) for P in ps.all_posets(n, "a")]
    print("coalgebra morphism on 1-label n<=5:", all(coalg_ok(P) for P in one))
    report("1-label n<=5", one)
    report("1-label SP n<=5", [P for P in one if ps.is_sp(P)])
    two = [P for n in range(1, 5) for P in ps.all_posets(n, "ab")]
    print("coalgebra morphism on 2-label n<=4:", all(coalg_ok(P) for P in two))
    report("2-label n<=4", two)
    report("2-label n<=4 no-autoconc", [P for P in two if not autoconc(P)])
    t1 = ps.par(ps.mk("a"), ps.seq(ps.mk("a"), ps.mk("b"))); t2 = ps.seq(ps.mk("a"), ps.par(ps.mk("a"), ps.mk("b")))
    print("LogsFail pair: Bool equal", phiB(t1) == phiB(t2), "| N equal", phiN(t1) == phiN(t2))
    A, B = ps.c_auto()
    print("C-auto pair: Bool equal", phiB(A) == phiB(B), "| N", dict(phiN(A)), dict(phiN(B)))
    V = ps.seq(ps.mk("a"), ps.par(ps.mk("a"), ps.mk("a"))); L = ps.op(V)
    print("V vs Lambda: N equal", phiN(V) == phiN(L), "| splits equal", spl(V, phiN) == spl(L, phiN))
    print("N poset phiN:", dict(phiN(ps.N())), "two_two:", dict(phiN(ps.two_two())))
