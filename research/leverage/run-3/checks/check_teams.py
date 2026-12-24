"""Card 02. Exact, unlabelled programs up to n=4 plus the crowns.
(a) for every program P and every H of dimension<=2 box form: the single test (words u1,u2 on endpoints) on P[s_H] equals ext(P,H)
(b) block orders of orders of dimension <=2 with <=5 points have interval dimension <=2
(c) interval dimension of S_2,S_3"""
import sys,itertools,time
sys.path.insert(0,r"C:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/hunt/lib")
import posets as ps
t0=time.time()
def exts(n,rel):  # linear extensions as position tuples
    return [p for p in itertools.permutations(range(n)) if all(p[a]<p[b] for a,b in rel)]
def ivs(n,rel): # interval orders on range(n) containing rel, as frozensets of pairs
    if n not in IV:
        IV[n]=[frozenset(r) for r in posets_on(n) if not any(1 for (a,b) in r for (c,d) in r if len({a,b,c,d})==4 and (a,d) not in r and (c,b) not in r)]
    return [r for r in IV[n] if rel<=r]
IV={};PO={}
def posets_on(n):
    if n in PO: return PO[n]
    if n==0: PO[0]=[frozenset()]; return PO[0]
    out=[];k=n-1
    for r in posets_on(n-1):
        for m in itertools.product((0,1,2),repeat=k):
            q=set(r)|{(i,k) for i in range(k) if m[i]==1}|{(k,i) for i in range(k) if m[i]==2}
            if all((a,d) in q for a,b in q for c,d in q if b==c): out.append(frozenset(q))
    PO[n]=out; return out
def idim(n,rel):
    if n<=4 or True:
        I=ivs(n,rel); rel=frozenset(rel)
        if rel in I: return 1
        for k in (2,3):
            # greedy cover: complement cover by intersections
            S={rel2 for rel2 in I}
            cur=set(S)
            for _ in range(k-1): cur={x&y for x in cur for y in S}
            if rel in cur: return k
        return 4
cnt=bad=0
def boxes(n,rel):
    """a pair of interval orders meeting in rel -> two endpoint words"""
    I=ivs(n,rel)
    for x in I:
        for y in I:
            if x&y==rel: return x,y
def word(n,I):
    "endpoint order: list of (x,'-')/(x,'+') with x+<y- iff x<_I y, by greedy: start whenever allowed"
    w=[];started=set();done=set()
    while len(done)<n:
        new=[x for x in range(n) if x not in started and all(a in done for a,b in I if b==x)]
        if new: w+=[(x,0) for x in new]; started|=set(new); continue
        # finish the running event with most successors
        r=max((x for x in started-done),key=lambda x:sum(a==x for a,b in I)); w.append((r,1)); done.add(r)
    pos={e:i for i,e in enumerate(w)}
    assert {(x,y) for x in range(n) for y in range(n) if pos[x,1]<pos[y,0]}==set(I)
    return pos
for n in (1,2,3,4):
    reps=[ps.mk('a'*n,r[1]) for r in ps.all_posets(n)]
    for H in reps:
        hr=frozenset(H[1]); x,y=boxes(n,hr); u=[word(n,x),word(n,y)]
        for P in reps:
            lhs=0 # choices g of an alternative for every occurrence; each letter used once, both words must linearise P[s]_g
            for g in itertools.product(range(n),repeat=n):
                if len(set(g))<n: continue
                lhs+=all(p[g[a],1]<p[g[b],0] for a,b in P[1] for p in u) and all(p[e,0]<p[e,1] for p in u for e in range(n))
            rhs=sum(all((f[a],f[b]) in hr for a,b in P[1]) for f in itertools.permutations(range(n)))
            cnt+=1; bad+=lhs!=rhs
print("(a) pairs (P,H):",cnt,"failures",bad,"%.1fs"%(time.time()-t0))
def parts(s):
    if not s: yield []; return
    f,*r=s
    for p in parts(r):
        yield [[f]]+p
        for i in range(len(p)): yield p[:i]+[[f]+p[i]]+p[i+1:]
c=b=0;seen={}
for n in range(1,6):
    for K in ps.all_posets(n):
        q=set(K[1])
        for pi in parts(list(range(n))):
            m=len(pi); h=frozenset((i,j) for i in range(m) for j in range(m) if i!=j and all((s,t) in q for s in pi[i] for t in pi[j]))
            if m<5:
                c+=1
                if h not in seen: seen[h]=idim(m,h)
                b+=seen[h]>2
print("(b) block orders",c,"with interval dimension >2:",b,"%.1fs"%(time.time()-t0))
def two(rel): return any(len({a,b,c,d})==4 and (a,d) not in rel and (c,b) not in rel for a,b in rel for c,d in rel)
S3=frozenset((i,3+j) for i in range(3) for j in range(3) if i!=j)
print("idim S_2 =",idim(4,frozenset({(0,3),(1,2)})))
# S_3: every interval extension leaves at most one pair (i,3+i) unordered
P6=[]
ok=True;pairs=[(i,3+i) for i in range(3)]
for r in itertools.permutations(range(3),2): # adding nothing: two pairs both open contains an induced 2+2
    i,j=r; ok&= two({(i,3+j),(j,3+i)})
print("S_3: any two open pairs induce a 2+2:",ok)
print("total %.1fs"%(time.time()-t0))
