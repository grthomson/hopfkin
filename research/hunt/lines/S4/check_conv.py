# S4 check: three-phase convolution Z = zeta_x * alpha_y * zeta_z and alpha_y = zeta_{-y} o S.
# Uses the shared library only. Controls + all unlabelled posets n <= 5.
import sys, itertools
sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps

def padd(u, v, c=1):
    w = dict(u)
    for k, x in v.items():
        w[k] = w.get(k, 0) + c * x
        if w[k] == 0: del w[k]
    return w

def pmul(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out = padd(out, {tuple(i + j for i, j in zip(a, b)): 1}, x * y)
    return out

def Z(P):  # sum over cells of x^#d y^#a z^#p ; d<a<p, no two comparable actives
    n = ps.size(P); out = {}
    for f in itertools.product(range(3), repeat=n):
        if all(f[a] <= f[b] and not (f[a] == 1 and f[b] == 1) for (a, b) in P[1]):
            out = padd(out, {(f.count(0), f.count(1), f.count(2)): 1})
    return out

zx = lambda P: {(ps.size(P), 0, 0): 1}
zz = lambda P: {(0, 0, ps.size(P)): 1}
ay = lambda P: {(0, ps.size(P), 0): 1} if ps.is_antichain(P) else {}

def conv(f, g):
    return lambda P: [out := {}, [out := padd(out, pmul(f(a), g(b)), c) for (a, b), c in ps.delta(P).items()], out][2]

three = conv(conv(zx, ay), zz)

def alpha_via_S(P):  # zeta_{-y}(S P) : sum of antipode coefficients times (-y)^n
    s = sum(ps.antipode(P).values()); n = ps.size(P)
    return {(0, n, 0): s * (-1) ** n} if s else {}

bad1 = bad2 = tot = 0
Ps = [P for n in range(0, 6) for P in ps.all_posets(n)] + [f() for f in ps.CONTROLS.values()]
for P in Ps:
    tot += 1
    if Z(P) != three(P): bad1 += 1; print("Z != zeta*alpha*zeta:", P)
    if alpha_via_S(P) != ay(P): bad2 += 1; print("alpha != zeta_{-y} o S:", P)
print(f"posets checked {tot}; Z = zx*ay*zz failures {bad1}; alpha = zeta_(-y) o S failures {bad2}")
