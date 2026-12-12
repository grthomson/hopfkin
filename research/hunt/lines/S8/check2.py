"""S8 check2: classification of linear checkpoint semantics by phi1 on ;-irreducibles.
 (a) lift formula Phi = sum_k phi1^{(x)k} Dbar^{k-1} reproduces Log, St, SF
 (b) Phi_Irr (phi1 = identity on irreducibles) is a ;-morphism, coalgebra morphism, injective
 (c) phi1 not vanishing on products (2-chain -> letter c): lift is not a ;-morphism
 (d) C-shadow: set-level Log equates a||(a;b) and a;(a||b) (factor counts 1 vs 2)
 (e) C-auto: Phi_Irr and Log/St values on the pair
Run: python -I check2.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from spectrum import (all_posets, delta, dbar, seq, par, mk, size, EMPTY, seq_irreducible,
                      Log, St, SF, nullspace, rank, vadd, concat, deconcat)


def lift(phi1):
    memo = {}
    def Phi(P):
        if P == EMPTY:
            return {(): 1}
        if P in memo:
            return memo[P]
        out = dict(phi1(P))                      # k = 1
        for (a, b), c in dbar(P).items():         # first slice a, rest b
            out = vadd(out, concat(phi1(a), Phi(b)), c)
        memo[P] = out
        return out
    return Phi


def is_antichain(P):
    return len(P[1]) == 0


def prime(w):
    h = 0
    for i, x in enumerate(w):
        h += 1 if x[0] == 's' else -1
        if h == 0 and i < len(w) - 1:
            return False
    return h == 0


phi_Log = lambda P: {(P[0][0],): 1} if size(P) == 1 else {}
phi_St = lambda P: {(tuple(sorted(P[0])),): 1} if size(P) > 0 and is_antichain(P) else {}
phi_SF = lambda P: {(w,): c for w, c in dict(SF(P)).items() if prime(w)}
phi_Irr = lambda P: {(P,): 1} if seq_irreducible(P) else {}
phi_bad = lambda P: dict(phi_Log(P)) if size(P) == 1 else ({('c',): 1} if size(P) == 2 and len(P[1]) == 1 else {})


def flat(v):
    out = defaultdict(int)
    for w, c in v.items():
        out[tuple(x for p in w for x in p)] += c
    return {k: c for k, c in out.items() if c}


def main(L, N):
    B = {n: all_posets(n, L) for n in range(N + 1)}
    allP = [P for n in B for P in B[n]]
    LLog, LSt, LSF, LIrr, Lbad = lift(phi_Log), lift(phi_St), lift(phi_SF), lift(phi_Irr), lift(phi_bad)
    fa = sum(LLog(P) != dict(Log(P)) for P in allP) + sum(LSt(P) != dict(St(P)) for P in allP) \
        + sum(flat(LSF(P)) != dict(SF(P)) for P in allP)
    print(f"[{L} n<={N}] (a) lift != semantics (Log+St+SF):", fa)
    seqf = sum(LIrr(seq(P, Q)) != concat(LIrr(P), LIrr(Q)) for P in allP for Q in allP
               if size(P) + size(Q) <= N)
    cof = 0
    for P in allP:
        r = {}
        for (a, b), c in delta(P).items():
            for w1, x in LIrr(a).items():
                for w2, y in LIrr(b).items():
                    r = vadd(r, {(w1, w2): 1}, c * x * y)
        cof += deconcat(LIrr(P)) != r
    inj = [(len(B[n]), len(nullspace(B[n], LIrr))) for n in range(1, N + 1)]
    print("    (b) Phi_Irr ;-failures", seqf, "coalgebra failures", cof, "(#classes, dim ker) per n:", inj)
    badseq = sum(Lbad(seq(P, Q)) != concat(Lbad(P), Lbad(Q)) for P in allP for Q in allP
                 if size(P) + size(Q) <= N)
    print("    (c) phi1(2-chain)=c: ;-failures of lift", badseq)


if __name__ == '__main__':
    main(('a',), 5)
    main(('a', 'b'), 3)
    a, b = mk(['a'], []), mk(['b'], [])
    X, Y = par(a, seq(a, b)), seq(a, par(a, b))
    print("(d) set Log equal:", set(dict(Log(X))) == set(dict(Log(Y))),
          "| multiset Log equal:", dict(Log(X)) == dict(Log(Y)),
          "| irreducible:", seq_irreducible(X), seq_irreducible(Y))
    pt = a; C2 = seq(pt, pt); A2 = par(pt, pt)
    P1 = par(par(C2, C2), C2); P2 = par(C2, seq(A2, A2))
    LIrr = lift(phi_Irr)
    print("(e) C-auto: Phi_Irr(P1)==Phi_Irr(P2):", LIrr(P1) == LIrr(P2),
          "| Log", dict(Log(P1)), dict(Log(P2)))
