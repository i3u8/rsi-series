# Continuous check: profiles of K real blocks (sum 1), cost C(profile) = optimal grouping tree
# (exact over all set partitions of the block indices), free = single block or size <= beta.
# Random restarts + hill climbing to look for profiles worse than 5 equal blocks.
import math, random, sys
from functools import lru_cache
beta=float(sys.argv[1]); seed=int(sys.argv[2]); random.seed(seed)
def setparts(items):
    if not items: yield []; return
    f,rest=items[0],items[1:]
    for p in setparts(rest):
        for i in range(len(p)): yield p[:i]+[[f]+p[i]]+p[i+1:]
        yield [[f]]+p
PARTS={k:[ [sum(1<<i for i in g) for g in p] for p in setparts(list(range(k))) if len(p)>=2] for k in range(2,9)}
def C(sz):
    K=len(sz); tot={}
    for m in range(1,1<<K): tot[m]=sum(sz[i] for i in range(K) if m>>i&1)
    memo={}
    def c(m):
        if m in memo: return memo[m]
        idx=[i for i in range(K) if m>>i&1]
        if len(idx)==1 or tot[m]<=beta+1e-12: memo[m]=0.0; return 0.0
        s=tot[m]; best=1e9
        for p in PARTS[len(idx)]:
            gs=[sum(1<<idx[j] for j in range(len(idx)) if g>>j&1) for g in p]
            h=-sum(tot[g]*math.log2(tot[g]/s) for g in gs)/2
            if h>=best: continue
            best=min(best,h+max(c(g) for g in gs))
        memo[m]=best; return best
    return c((1<<K)-1)
ref=0.5*(-(0.4*math.log2(0.4)+0.6*math.log2(0.6)))+0.3*math.log2(3)
assert abs(C([0.2]*5)-ref)<1e-12 and abs(ref-math.log2(math.sqrt(5)/2**0.2))<1e-12
# many blocks: K > 8 is out of reach here; covered by k equal blocks (k <= 80) and by Lemma A (regress.py)
sys.path.insert(0, __file__.rsplit("/", 1)[0]); from regress import eqcost
if beta>=0.25: assert max(eqcost(k,beta) for k in range(2,81))<=ref+1e-12
if beta<2/9: assert eqcost(9,beta)>ref
best=(0,None)
for K in range(2,9):
    for r in range(int(sys.argv[3])):
        x=[random.random() for _ in range(K)]; s=sum(x); x=[a/s for a in x]; v=C(x); step=0.1
        while step>1e-4:
            y=[max(1e-6,a+random.gauss(0,step)) for a in x]; s=sum(y); y=[a/s for a in y]; w=C(y)
            if w>v: x,v=y,w
            else: step*=0.97
        if v>best[0]: best=(v,sorted(x,reverse=True))
    assert beta<0.25 or best[0]<=ref+1e-9
    print("beta=%.3f K<=%d best %.6f ref %.6f %s"%(beta,K,best[0],ref,[round(a,4) for a in best[1]]),flush=True)
