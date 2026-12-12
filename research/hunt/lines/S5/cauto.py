"""C-auto: X = (a;a)||(a;a)||(a;a), Y = (a;a)||((a||a);(a||a)). Compare |Atom|, Gamma_weak,
Gamma_strict (P = P^op for both up to iso, so Gamma_strict(P^op) = Gamma_strict(P))."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from antipode import atoms, gamma, op
G = frozenset(range(6))
X = frozenset({(0, 1), (2, 3), (4, 5)})
Y = frozenset({(0, 1), (2, 4), (2, 5), (3, 4), (3, 5)})
for name, P in (("X", X), ("Y", Y)):
    print(name, "|Atom| =", sum(1 for _ in atoms(G, P)))
gw = [gamma(G, P, False) for P in (X, Y)]
gs = [gamma(G, op(P), True) for P in (X, Y)]
print("Gamma_weak equal:", gw[0] == gw[1])
print("Gamma_strict(P^op) equal (QSym undo schedules):", gs[0] == gs[1])
print("X strict:", sorted(gs[0].items()))
print("Y strict:", sorted(gs[1].items()))
