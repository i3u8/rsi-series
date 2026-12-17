import random, itertools
def partners(X):
    st=[];P={}
    for i,c in enumerate(X):
        if c=='(':st.append(i)
        else:
            if not st: return None
            j=st.pop();P[j]=i;P[i]=j
    return P if not st else None
def ted_le1_del(X,Y):
    P=partners(X); assert P is not None and partners(Y) is not None
    for o in range(len(X)):
        if X[o]=='(':
            c=P[o]; Z=X[:o]+X[o+1:c]+X[c+1:]
            if Z==Y: return True
    return False
U='(()'; V='())'
def build(S,m):
    Sp=''.join({'(':')',')':'('}[c] for c in reversed(S))
    X='('+U*m+S+V*m+')'+U*m+Sp+V*m   # p=0, q=index of the ')' after V^m
    q=1+len(U*m+S+V*m)
    return X,q
random.seed(1)
res={}
for m in range(3,8):
  for _ in range(300):
    slots=[random.choice(['((','))','()',')(']) for _ in range(m)]
    S=''.join(slots); e=S.count('(')-S.count(')')
    if e not in (0,2): continue
    X,q=build(S,m)
    if partners(X) is None: continue
    Y=X[1:q]+X[q+1:]
    if partners(Y) is None: res.setdefault(('Yinvalid',e),0); res[('Yinvalid',e)]+=1; continue
    r=ted_le1_del(X,Y); res[(e,r)]=res.get((e,r),0)+1
print(res)
