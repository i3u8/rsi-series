# Exploration: lambda-specialized decomposition cost C(mu) on a grid (block sizes in units n/G).
# C(mu)=0 if mu is one block or |mu|<=bG (table); else min over groupings of mu into >=2 groups of
# 1/2*log2 multinomial(|mu|; group sizes) + max over non-free groups C(group).
import math, sys, itertools
from functools import lru_cache
G=int(sys.argv[1]); bG=int(sys.argv[2])
def xlg(x): return x*math.log2(x) if x>0 else 0.0
def subs(mu):  # mu: tuple of (size,count); all sub-multisets as count tuples
    return list(itertools.product(*[range(c+1) for _,c in mu]))
C={}
def key(sizes): return tuple(sorted(sizes))
def free(sz): return len(sz)<=1 or sum(sz)<=bG
def cost(sz):
    sz=key(sz)
    if free(sz): return 0.0
    if sz in C: return C[sz]
    distinct=sorted(set(sz),reverse=True); mu=[(d,sz.count(d)) for d in distinct]
    S=subs(mu); idx={v:i for i,v in enumerate(S)}
    def tosz(v): return [d for (d,_),k in zip(mu,v) for _ in range(k)]
    full=tuple(c for _,c in mu)
    info={}
    for v in S:
        if v==full or sum(v)==0: continue
        s=tosz(v); info[v]=(cost(s), sum(s))
    ths=sorted(set([0.0]+[c for c,_ in info.values()]))
    s=sum(sz); best_total=float('inf')
    for c in ths:
        if c>=best_total: break
        ok={v:xlg(t) for v,(cv,t) in info.items() if cv<=c+1e-12}
        best={}
        for v in sorted(S,key=sum):
            if sum(v)==0: best[v]=0.0; continue
            i=next(j for j,k in enumerate(v) if k>0)  # largest present size must be in group
            b=-1e18
            for g,w in ok.items():
                if g[i]==0: continue
                if all(a<=bb for a,bb in zip(g,v)):
                    r=tuple(bb-a for a,bb in zip(g,v))
                    if best[r]>-1e17: b=max(b,w+best[r])
            best[v]=b
        if best[full]<-1e17: continue
        tot=0.5*(xlg(s)-best[full])+c
        best_total=min(best_total,tot)
    C[sz]=best_total; return best_total
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
res=sorted(((cost(p)/G,p) for p in parts(G)),reverse=True)
b=bG/G; tab=-(b*math.log2(b)+(1-b)*math.log2(1-b))+b/2
print("G=%d beta=%.3f table(H+b/2)=%.4f"%(G,b,tab))
for e,p in res[:6]: print("  %.4f %s"%(e,p))
ref=math.log2(math.sqrt(5)/2**0.2)   # 5 equal blocks: 1/2 H(2/5) + (3/10) log2 3
tabc=-(b*math.log2(b)+(1-b)*math.log2(1-b))+b if b<=2/3 else math.log2(3)   # classical DP table
print("  ref %.6f  classical-DP table %.4f"%(ref,tabc))
assert b<0.25 or res[0][0]<=ref+1e-9   # grid profiles only
# many blocks (off the grid): k equal blocks of size n/k, k <= 80, exact trees (regress.eqcost)
sys.path.insert(0, __file__.rsplit("/", 1)[0]); from regress import eqcost
eq=max((eqcost(k,b),k) for k in range(2,81)); print("  equal blocks k<=80: worst %.6f at k=%d"%eq)
if b>=0.25: assert eq[0]<=ref+1e-12
if b<2/9: assert eqcost(9,b)>ref   # below 2/9 nine blocks of n/9 beat c*: the table must reach n/4
if G%5==0 and 5*bG<2*G: assert abs(res[0][0]-ref)<1e-9 and res[0][1]==(G//5,)*5
