"""Boolean-shadow detail: for each non-basis poset, its Boolean class and the basis posets whose
supports lie inside its support (their union equals it iff the 'join straightening' holds)."""
import sys, importlib.util
spec = importlib.util.spec_from_file_location("sc", __file__.replace("bool_detail.py", "shadow_check.py"))
sc = importlib.util.module_from_spec(spec); spec.loader.exec_module(sc)
ps = sc.ps
which = sys.argv[1]; n = int(sys.argv[2])
rels = {k: (sc.good_rels(k) if which == "good" else sc.win_rels(k)) for k in range(1, n + 1)}
cls = sc.is_semi if which == "good" else ps.is_interval
Ps = ps.all_posets(n); fam = sc.functionals(n, rels)
T = {P: sc.table(P, fam, True) for P in Ps}
S = {P: frozenset(k for k, m in T[P].items() if m) for P in Ps}
for P in Ps:
    if cls(P): continue
    same = [Q[1] for Q in Ps if Q != P and S[Q] == S[P]]
    inside = [Q[1] for Q in Ps if cls(Q) and S[Q] <= S[P]]
    print(P[1], "| same support:", same, "| basis supports inside:", inside)
# is the Boolean equivalence monotone wrt the linear one? count pairs of distinct basis posets with equal support
print("basis pairs Boolean-identified:", sum(1 for i, P in enumerate(Ps) for Q in Ps[i+1:] if cls(P) and cls(Q) and S[P] == S[Q]))
