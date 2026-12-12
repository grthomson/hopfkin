"""S2 checks 8-9.
 8. explicit kernel generators: letters on SP (n=2), steps on SP (n=3), pointer-free Dyck on SP (n=4)
 9. primitives of span(SP_n) under the checkpoint coproduct (reduced), their dimensions, and the
    rank of the ST observation on them (it must equal the dimension if the conjecture holds;
    by the connected-coalgebra lemma the conjecture in degree n is equivalent to this,
    given it in lower degrees).
"""
from collections import Counter
import observe as ob
import runs as rn

def show(n, k, rows):
    return " + ".join(f"({c}){ob.name(n, P)}" for c, P in zip(k, rows) if c != 0)

def kernels():
    for nm, n, cls in [("letters", 2, lambda n, P: ob.is_chain(n, P)),
                       ("steps", 3, lambda n, P: ob.is_weak(n, P))]:
        SP = [P for P in ob.all_posets(n) if ob.is_sp(n, P)]
        cols = [Q for Q in ob.all_posets(n) if cls(n, Q)]
        M = [[ob.ext(n, P, Q) for Q in cols] for P in SP]
        for k in ob.kernel(M):
            print(f"8. {nm} kernel on SP, n={n}: {show(n, k, SP)}")
    n = 4
    SP = [P for P in ob.all_posets(n) if ob.is_sp(n, P)]
    cs = [Counter(tuple('+' if s == '+' else '-' for s in w) for w in rn.runs(n, P)) for P in SP]
    keys = sorted(set().union(*cs))
    M = [[c[k] for k in keys] for c in cs]
    for k in ob.kernel(M):
        print(f"8. Dyck kernel on SP, n=4: {show(n, k, SP)}")

def primitives():
    SPs = {n: [P for P in ob.all_posets(n) if ob.is_sp(n, P)] for n in range(0, 6)}
    SPs[0] = [()]
    for n in range(2, 6):
        SP = SPs[n]
        # reduced coproduct coordinates: (k, P1 canon, P2 canon) for 0<k<n
        coords = {}
        rows = []
        for P in SP:
            v = Counter()
            for D in rn.configs(n, P):
                if 0 < len(D) < n:
                    Dc = [x for x in range(n) if x not in D]
                    n1, r1 = rn.restrict(n, P, D); n2, r2 = rn.restrict(n, P, Dc)
                    v[(ob.canon(n1, r1), ob.canon(n2, r2), n1)] += 1
            rows.append(v)
        keys = sorted(set().union(*rows), key=str)
        M = [[r[k] for k in keys] for r in rows]
        basis = ob.kernel(M) if keys else [[1 if i == j else 0 for i in range(len(SP))] for j in range(len(SP))]
        INT = [Q for Q in ob.all_posets(n) if ob.is_interval(n, Q)]
        E = [[ob.ext(n, P, Q) for Q in INT] for P in SP]
        img = [[sum(b[i] * E[i][j] for i in range(len(SP))) for j in range(len(INT))] for b in basis]
        print(f"9. n={n}: SP {len(SP)}, primitives dim {len(basis)}, ST rank on primitives {ob.rank(img)}")
        if n <= 3:
            for b in basis:
                print("     prim:", show(n, b, SP))

if __name__ == "__main__":
    kernels()
    primitives()
