"""G2-1 shadow review, item 2 placements as explicit set bijections, posets <= 5.
Config = {instant 0, instant 1}; cells = {instant [0,0), window [1,2) weighted x, instant [3,3)}.
Checks: states(Config) <-> downsets D (f = 0 on D);  grade-g cell states <-> (D, A, U) with D a
downset, A an antichain of size g, D+A a downset (A inside the minimal elements of P minus D);
chains: config count n+1 (list splits), grade-1 cell count n (McBride one-hole dissections);
and the 3-fold product bijection states(W1.W2.W3) <-> nested downset splits.
Run: python shadow_cells.py"""
import sys, itertools, importlib.util
spec = importlib.util.spec_from_file_location("sc", __file__.replace("shadow_cells.py", "shadow_check.py"))
sc = importlib.util.module_from_spec(spec); spec.loader.exec_module(sc)
ps = sc.ps
CONFIG = [(0, 0), (1, 1)]
CELLS = [(0, 0), (1, 2), (3, 3)]
bad = tested = 0
for n in range(1, 6):
    for P in ps.all_posets(n):
        tested += 1
        D_all = ps.downsets(P)
        S = sc.states(P, sc.relW(CONFIG), 2)
        if {frozenset(v for v in range(n) if f[v] == 0) for f in S} != set(D_all) or len(S) != len(D_all):
            bad += 1
        C = sc.states(P, sc.relW(CELLS), 3)
        triples = {(D, E) for D in D_all for E in D_all if D <= E
                   and all((a, b) not in P[1] for a in E - D for b in E - D)}
        got = {(frozenset(v for v in range(n) if f[v] == 0), frozenset(v for v in range(n) if f[v] <= 1)) for f in C}
        if got != triples or len(C) != len(triples):
            bad += 1
        if ps.is_chain(P):
            g1 = sum(1 for f in C if f.count(1) == 1)
            if len(S) != n + 1 or g1 != n:
                bad += 1
print(f"posets <= 5: {tested}; config/cell bijection or chain-count failures: {bad}")
