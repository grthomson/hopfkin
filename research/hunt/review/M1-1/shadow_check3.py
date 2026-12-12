"""M1-1 shadow, part 3: zero-set shadow Z_C = {P : no C-shaped extension}.
ideal: P in Z => P||R in Z.  coideal: P in Z => every downset split has a factor in Z."""
import sys, itertools, random
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/review/M1-1")
from shadow_check import PO, ALL, E, NAMED, hereditary, seq_closed, ps

def ztests(C, nmax):
    Z = {P for n in range(nmax + 1) for P in PO[n] if not any(E(P, Q) for Q in PO[n] if Q in C)}
    ideal = all(ps.par(P, R) in Z for P in Z for b in range(nmax - ps.size(P) + 1) for R in PO[b])
    co = all(any(ps.restrict(P, D) in Z or ps.restrict(P, set(range(ps.size(P))) - D) in Z for D in ps.downsets(P))
             if False else
             all(ps.restrict(P, D) in Z or ps.restrict(P, set(range(ps.size(P))) - D) in Z for D in ps.downsets(P))
             for P in Z)
    return ideal, co

for name, pred in NAMED.items():
    C = {P for P in ALL if pred(P)}
    print(name, "zero-set ideal, coideal:", ztests(C, 5), "hered, ;-closed:", hereditary(C), seq_closed(C, 5))

bad = 0
small = [P for n in range(4) for P in PO[n] if P != ps.EMPTY]
for mask in range(1 << len(small)):
    C = {ps.EMPTY} | {small[i] for i in range(len(small)) if mask >> i & 1}
    i, c = ztests(C, 3)
    bad += (i != hereditary(C)) + (c != seq_closed(C, 3))
print("exhaustive size<=3 (256 classes): zero-set criterion mismatches:", bad)
rnd = random.Random(2); bad = 0; nh = ns = 0
small4 = [P for n in range(5) for P in PO[n] if P != ps.EMPTY]
for t in range(3000):
    p = rnd.choice([0.5, 0.8, 0.95, 0.99])
    C = {ps.EMPTY} | {P for P in small4 if rnd.random() < p}
    # half the samples: hereditary closure-downwards (keep only Q with all restrictions present) to get hereditary cases
    if t % 2:
        C = {Q for Q in C if all(R in C for R in {ps.restrict(Q, s) for r in range(ps.size(Q) + 1) for s in itertools.combinations(range(ps.size(Q)), r)})}
    i, c = ztests(C, 4)
    h, s = hereditary(C), seq_closed(C, 4)
    nh += h; ns += s
    bad += (i != h) + (c != s)
print("random size<=4 (3000 classes; hereditary %d, ;-closed %d): zero-set criterion mismatches: %d" % (nh, ns, bad))
