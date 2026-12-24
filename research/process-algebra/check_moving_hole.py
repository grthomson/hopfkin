"""Moving holes. (1) derivative of the cyclic quotient X^(n+1)/C_(n+1) is X^n: contexts of necklaces with one marked bead removed are words.
(2) for every group G acting on itself, X^|G|/G has derivative X^(|G|-1): tried for C2xC2 and S3. (3) ordinary pair: derivative 2X."""
import itertools
def orbits(G,mul,letters):
    """contexts of X^G/G: colourings of G with one position replaced by '*', up to left translation"""
    n=len(G); seen=set()
    for w in itertools.product(letters,repeat=n-1):
        for h in range(n):
            c=list(w[:h])+['*']+list(w[h:])
            seen.add(min(tuple(c[G.index(mul(g,x))] for x in G) for g in G))
    return len(seen)
cyc=lambda n:(list(range(n)),lambda a,b:(a+b)%n)
for n in range(1,6):
    for k in (1,2,3): assert orbits(*cyc(n+1),'abc'[:k])==k**n,(n,k)
V=list(itertools.product((0,1),repeat=2)); assert all(orbits(V,lambda a,b:((a[0]+b[0])%2,(a[1]+b[1])%2),'abc'[:k])==k**3 for k in (1,2,3))
S=list(itertools.permutations(range(3))); assert all(orbits(S,lambda a,b:tuple(a[i] for i in b),'ab'[:k])==k**5 for k in (1,2))
assert orbits([0],lambda a,b:0,'ab')==1
print('ok')
