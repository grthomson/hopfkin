"""C-auto under the Boolean shadow: compare supports of weighted good state series (k <= 6 statuses, full support)."""
import sys, importlib.util
spec = importlib.util.spec_from_file_location("sc", __file__.replace("cauto_bool.py", "shadow_check.py"))
sc = importlib.util.module_from_spec(spec); spec.loader.exec_module(sc)
ps = sc.ps
A, B = ps.c_auto()
def supp(P, R, k):
    n = ps.size(P); preds = [[a for (a, b) in P[1] if b == v] for v in range(n)]
    order = sorted(range(n), key=lambda v: len(preds[v]))  # c_auto labels: preds first via topo
    # topological order
    topo, seen = [], set()
    def visit(v):
        if v in seen: return
        for a in preds[v]: visit(a)
        seen.add(v); topo.append(v)
    for v in range(n): visit(v)
    out = {}; f = [None] * n
    def rec(i):
        if i == n:
            c = tuple(f.count(s) for s in range(k))
            if 0 not in c: out[c] = out.get(c, 0) + 1
            return
        v = topo[i]
        for s in range(k):
            if all((f[a], s) in R for a in preds[v]):
                f[v] = s; rec(i + 1)
        f[v] = None
    rec(0); return out
diffN = diffB = 0; tot = 0
for k in range(1, 7):
    for R in sc.good_rels(k):
        tot += 1
        a, b = supp(A, R, k), supp(B, R, k)
        if a != b: diffN += 1
        if set(a) != set(b): diffB += 1
print(f"good structures k<=6: {tot}; separate with counts: {diffN}; separate with Boolean supports: {diffB}")
R = frozenset((s, t) for s in range(6) for t in range(6) if s < t)
print("strict 6-chain counts:", supp(A, R, 6), supp(B, R, 6))
