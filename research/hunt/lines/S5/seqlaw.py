"""Lemma check: antipode of an ordinal sum (P;Q = P below Q, all cross relations).
  S(P;Q) = S(P)S(Q) - sum_{U upset of P, V downset of Q, both nonempty}
                         S(P - U) * (P|U ; Q|V) * S(Q - V)
All labelled P on {0..p-1}, Q on {p..p+q-1}, p+q <= 5, p,q >= 1.
Run: python -I seqlaw.py
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from antipode import all_posets, antipode, downsets, restrict, add, mul  # noqa: E402


def seq(gP, rP, gQ, rQ):
    return (gP | gQ, rP | rQ | frozenset((a, b) for a in gP for b in gQ))


def S(g, r):
    return dict(antipode(g, r))


def main():
    tot = ok = 0
    for p in range(1, 5):
        for q in range(1, 6 - p):
            gP = frozenset(range(p))
            gQ = frozenset(range(p, p + q))
            for rP in all_posets(p):
                for rQ0 in all_posets(q):
                    rQ = frozenset((a + p, b + p) for (a, b) in rQ0)
                    lhs = S(*seq(gP, rP, gQ, rQ))
                    rhs = mul(S(gP, rP), S(gQ, rQ))
                    for D in downsets(gP, rP):
                        U = gP - D
                        if not U:
                            continue
                        for V in downsets(gQ, rQ):
                            if not V:
                                continue
                            mid = {seq(U, restrict(rP, U), V, restrict(rQ, V)): 1}
                            Vc = gQ - V
                            term = mul(mul(S(D, restrict(rP, D)), mid), S(Vc, restrict(rQ, Vc)))
                            for k, c in term.items():
                                add(rhs, k, -c)
                    tot += 1
                    ok += (lhs == rhs)
    print(f"ordinal-sum antipode law: {ok}/{tot} pairs (p+q<=5)")


if __name__ == "__main__":
    main()
