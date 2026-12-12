"""S6 conjecture test: is the connected part of the collage (dual) product pre-Lie?

For connected posets x, y: x |> y := sum over connected R of c^R_{x,y} R*, where
c^R_{x,y} = #{D in Config R : R|D ~ x, R|D^c ~ y}  (x below, y above).
So x* . y* = c (x||y)* + x |> y in H*.  If |> were (left or right) pre-Lie, H* would be
U(pre-Lie), a Grossman-Larson-type algebra (as CK* = GL).  Checked on connected x, y, z
with |x|+|y|+|z| <= 5.
"""
from collections import defaultdict
from dual_check import all_posets, coprod_keys, Poset

def connected(P):
    adj = defaultdict(set)
    for (a, b) in P.lt:
        adj[a].add(b); adj[b].add(a)
    if P.n == 0:
        return False
    seen, st = {0}, [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == P.n

pos = {}
for n in range(1, 6):
    pos.update(all_posets(n))
conn = {k for k, P in pos.items() if connected(P)}
C = {k: coprod_keys(P) for k, P in pos.items() if k in conn}

def tri(x, y):
    r = defaultdict(int)
    for R, cop in C.items():
        for (p, q), m in cop.items():
            if p in x and q in y:
                r[R] += m * x[p] * y[q]
    return {k: v for k, v in r.items() if v}

def sub(a, b):
    r = defaultdict(int, a)
    for k, v in b.items():
        r[k] -= v
    return {k: v for k, v in r.items() if v}

ck = sorted(conn, key=lambda k: pos[k].n)
left_fail = right_fail = 0
n_tested = 0
first_left = first_right = None
for x in ck:
    for y in ck:
        for z in ck:
            if pos[x].n + pos[y].n + pos[z].n > 5:
                continue
            n_tested += 1
            X, Y, Z = {x: 1}, {y: 1}, {z: 1}
            ass = lambda u, v, w: sub(tri(tri(u, v), w), tri(u, tri(v, w)))
            if ass(X, Y, Z) != ass(Y, X, Z):
                left_fail += 1
                first_left = first_left or (x, y, z)
            if ass(X, Y, Z) != ass(X, Z, Y):
                right_fail += 1
                first_right = first_right or (x, y, z)
print("connected posets by size:", [sum(1 for k in conn if pos[k].n == n) for n in range(1, 6)])
print("triples tested:", n_tested)
print("left-symmetric associator failures:", left_fail, "first:", first_left)
print("right-symmetric associator failures:", right_fail, "first:", first_right)
if first_left:
    x, y, z = first_left
    print("  assoc(x,y,z) =", sub(tri(tri({x:1},{y:1}),{z:1}), tri({x:1}, tri({y:1},{z:1}))))
    print("  assoc(y,x,z) =", sub(tri(tri({y:1},{x:1}),{z:1}), tri({y:1}, tri({x:1},{z:1}))))

# ---- control (C-root / C-anti): the same test restricted to rooted trees (roots maximal),
# i.e. projecting H* onto CK* = Grossman-Larson.  There the connected part must be pre-Lie.
def is_tree(P):
    if not connected(P):
        return False
    for a in range(P.n):
        ups = [b for b in range(P.n) if (a, b) in P.lt]
        # up-set of a must be a chain
        for b in ups:
            for c in ups:
                if b != c and (b, c) not in P.lt and (c, b) not in P.lt:
                    return False
    return True

trees = {k for k in conn if is_tree(pos[k])}
CT = {k: v for k, v in C.items() if k in trees}
def triT(x, y):
    r = defaultdict(int)
    for R, cop in CT.items():
        for (p, q), m in cop.items():
            if p in x and q in y:
                r[R] += m * x[p] * y[q]
    return {k: v for k, v in r.items() if v}
tk = sorted(trees, key=lambda k: pos[k].n)
lf = rf = nt = 0
for x in tk:
    for y in tk:
        for z in tk:
            if pos[x].n + pos[y].n + pos[z].n > 5:
                continue
            nt += 1
            ass = lambda u, v, w: sub(triT(triT(u, v), w), triT(u, triT(v, w)))
            if ass({x:1}, {y:1}, {z:1}) != ass({y:1}, {x:1}, {z:1}):
                lf += 1
            if ass({x:1}, {y:1}, {z:1}) != ass({x:1}, {z:1}, {y:1}):
                rf += 1
print("rooted trees (roots maximal) by size:", [sum(1 for k in trees if pos[k].n == n) for n in range(1, 6)])
print("tree triples tested:", nt, " left-symmetric failures:", lf, " right-symmetric failures:", rf)
