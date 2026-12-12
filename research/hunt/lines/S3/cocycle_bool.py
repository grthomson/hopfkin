"""S3 check, set-level shadow of cocycle.py: Gamma(P) = SET of iso classes
{grow_T(P) : T in S(P)} for a family S(P) of Aut-orbits of down-sets.
Relational cocycle law: supp Delta(Gamma P) = (Gamma P x {1}) u (id x Gamma)(supp Delta P),
as sets of pairs of iso classes. Enumerate all solutions level by level.
"""
import sys, itertools
from cocycle import all_posets, downsets, grow, delta, marked_key

EMPTY = (0, ())

def main(N, mode):
    posets = all_posets(N)
    orbits = {}
    for n in range(N):
        for P in posets[n]:
            _, rel = P
            ob = {}
            for T in downsets(n, rel):
                ob.setdefault(marked_key(n, rel, T), []).append(T)
            orbits[P] = [(k, grow(n, rel, Ts[0])) for k, Ts in ob.items()]
    dcache = {}
    def supp(P):
        if P not in dcache:
            dcache[P] = set(delta(P).keys())
        return dcache[P]
    sols = [dict()]  # each: P -> frozenset of grown posets
    for n in range(N):
        new = []
        for sol in sols:
            # per P at this level independent: collect options for each P
            options = []
            for P in posets[n]:
                obs = orbits[P]
                opts = []
                for bits in range(1 << len(obs)):
                    G = frozenset(obs[i][1] for i in range(len(obs)) if bits >> i & 1)
                    s2 = dict(sol); s2[P] = G
                    lhs = set()
                    for g in G:
                        lhs |= supp(g)
                    rhs = set()
                    if mode == 'cocycle':
                        rhs |= {(g, EMPTY) for g in G}
                    else:
                        for (L, R) in supp(P):
                            rhs |= {(g, R) for g in s2[L]}
                    for (L, R) in supp(P):
                        rhs |= {(L, g) for g in s2[R]}
                    if lhs == rhs:
                        opts.append(G)
                options.append((P, opts))
            for combo in itertools.product(*[o for _, o in options]):
                s2 = dict(sol)
                for (P, _), G in zip(options, combo):
                    s2[P] = G
                new.append(s2)
        sols = new
        print(f"  mode={mode}: after inputs of size {n}: {len(sols)} solutions")
    return sols, posets

def show(sols, posets, N):
    for s in sols:
        parts = []
        for n in range(N):
            for P in posets[n]:
                parts.append(f"{P[1]}->{sorted(g[1] for g in s[P])}")
        print('   ', ' | '.join(parts))

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for mode in ('cocycle', 'coderivation'):
        sols, posets = main(N, mode)
        if len(sols) <= 6:
            show(sols, posets, min(N, 3))
