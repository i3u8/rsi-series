"""Theorem 8 of the README, step (2): exact algebra of the primal in weight coordinates, N symbolic (sympy).
 (i)  with X0 = (N(N-1)^2/4) [[s^2 a0, s b0],[s b0, c0]], X1 = (N-1) [[s^2 a1, s b1],[s b1, c1]], X2 = 4e/(N-4), s = N^(-1/2),
      the Johnson weights w_e = kappa_e (J C)_e of C = g Sp (pre) and g Sm (post) are
      pre:  w0 = c0 + 2 s b0 + s^2 a0,  w1 = a0 (1-2s^2)/2 - 2 s b0 + 2 s^2 c0/(1-2s^2) + c1 + 2 s b1 + s^2 a1,
            w2 = a1 (1-3s^2) - 2 s b1 + s^2 c1/(1-3s^2) + e;   post: the same with b0, b1 -> -b0, -b1;
 (ii) kappa = (2s^4/(1-s^2), 2s^2, (1-3s^2)/(1-s^2)) sums to 1, so halting d lowers the mass sum_e w_e = C[2] by d;
 (iii) the step rule of the README (Theorem 8) (b0, b1 from differences, c1 rule, a1, a0, c0 from E1-E3) reproduces W_t (pre) and
      W_{t+1} + kappa d (post) identically;  (iv) the forced first step g = 1/N gives W(s) = ((1-4s^2)^2, 8s^2(1-2s^2), 0)."""
import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sympy as sp, findallk as K
N=sp.symbols('N',positive=True); s=sp.symbols('s',positive=True)
xs=list(range(7,12)); data=[K.blocks_exact(2,x) for x in xs]
def poly(vals): return sp.expand(sp.interpolate(list(zip(xs,vals)),N))
blk=[]
for b in range(len(data[0])):
    sh=data[0][b].shape
    blk.append([[[poly([int(D[b][q,i,j]) for D in data]) for j in range(sh[2])] for i in range(sh[1])] for q in range(sh[0])])
for x in range(12,16):
    ch=K.blocks_exact(2,x)
    for b in range(3):
        for q in range(7):
            for i in range(len(blk[b][q])):
                for j in range(len(blk[b][q][i])): assert blk[b][q][i][j].subs(N,x)==int(ch[b][q,i,j])
Sp,Sm=K.sums(2,1000)
cnt=[sp.sympify(c) for c in (N-4,4,N-3,2,1,N-2,2)]; jj=[0,0,1,1,1,2,2]; sg=[1,-1,1,-1,1,1,1]
for q in range(7): assert Sp[q,jj[q]]==cnt[q].subs(N,1000) and Sm[q,jj[q]]==sg[q]*cnt[q].subs(N,1000) and sum(abs(Sp[q]))==abs(Sp[q,jj[q]])
for x in (9,13): 
    Spx,Smx=K.sums(2,x)
    for q in range(7): assert Spx[q,jj[q]]==cnt[q].subs(N,x) and Smx[q,jj[q]]==sg[q]*cnt[q].subs(N,x)
g=sp.symbols('g0:7')
X=[sp.Matrix(len(blk[b][0]),len(blk[b][0]),lambda i,j: sum(g[q]*blk[b][q][i][j] for q in range(7))) for b in range(3)]
a0,b0,c0,a1,b1,c1,e=sp.symbols('a0 b0 c0 a1 b1 c1 e')
tgt=[(N*(N-1)**2/4)*sp.Matrix([[a0/N,b0/sp.sqrt(N)],[b0/sp.sqrt(N),c0]]),(N-1)*sp.Matrix([[a1/N,b1/sp.sqrt(N)],[b1/sp.sqrt(N),c1]]),sp.Matrix([[4*e/(N-4)]])]
eqs=[X[b][i,j]-tgt[b][i,j] for b in range(3) for i in range(X[b].shape[0]) for j in range(i,X[b].shape[0])]
sol=sp.solve(eqs,g,dict=True); assert len(sol)==1; sol=sol[0]
C=[sum(g[q]*cnt[q] for q in range(7) if jj[q]==j) for j in range(3)]
P=[sum(g[q]*cnt[q]*sg[q] for q in range(7) if jj[q]==j) for j in range(3)]
J=sp.Matrix([[(N-2)*(N-3)/2,2*(N-2),1],[-(N-3),N-4,1],[1,-2,1]])
kap=[2/(N*(N-1)),2/N,(N-3)/(N-1)]
w=[sp.simplify((kap[i]*(J*sp.Matrix(C))[i]).subs(sol).subs(N,1/s**2)) for i in range(3)]
wP=[sp.simplify((kap[i]*(J*sp.Matrix(P))[i]).subs(sol).subs(N,1/s**2)) for i in range(3)]
pre=[c0+2*s*b0+s**2*a0, a0*(1-2*s**2)/2-2*s*b0+2*s**2*c0/(1-2*s**2)+c1+2*s*b1+s**2*a1, a1*(1-3*s**2)-2*s*b1+s**2*c1/(1-3*s**2)+e]
post=[v.subs({b0:-b0,b1:-b1},simultaneous=True) for v in pre]
for i in range(3): assert sp.simplify(w[i]-pre[i])==0 and sp.simplify(wP[i]-post[i])==0, i
assert sp.simplify(sum(kap)-1)==0 and sp.simplify(sum(J.T*sp.Matrix(kap))-sum((J.T*sp.Matrix(kap)))) == 0
assert sp.simplify(J.T*sp.Matrix(kap)-sp.Matrix([0,0,1]))==sp.zeros(3,1)          # sum_e w_e = C[2]
ks=[sp.simplify(k.subs(N,1/s**2)) for k in kap]; assert sp.simplify(ks[0]-2*s**4/(1-s**2))==0 and sp.simplify(ks[2]-(1-3*s**2)/(1-s**2))==0
# (iii) step rule
Wp=sp.symbols('p0:3'); Wn=sp.symbols('q0:3'); d,dl=sp.symbols('d delta')
mp=sum(Wp); mn=sum(Wn)
rule={}
B0=(Wp[0]-Wn[0]-ks[0]*d)/(4*s); B1=(Wn[2]+ks[2]*d-Wp[2])/(4*s)
wh=[(Wp[i]+Wn[i]+ks[i]*d)/2 for i in range(3)]
C1=(1+dl)*(1-3*s**2)*B1**2/wh[2]; A1=(wh[2]-s**2*C1/(1-3*s**2))/(1-3*s**2)
R=wh[1]-C1-s**2*A1; A0=(R-2*s**2*wh[0]/(1-2*s**2))/((1-2*s**2)/2-2*s**4/(1-2*s**2)); C0=wh[0]-s**2*A0
sub={a0:A0,b0:B0,c0:C0,a1:A1,b1:B1,c1:C1,e:0}
cons={d:mp-mn}
for i in range(3):
    assert sp.simplify((pre[i].subs(sub)-Wp[i]).subs(cons))==0, ("pre",i)
    assert sp.simplify((post[i].subs(sub)-Wn[i]-ks[i]*d).subs(cons))==0, ("post",i)
# M1 = delta b1^2 - s^2 c1^2/(1-3s^2)^2 and the t = 1 face: w2(pre) = 0, delta = 1 gives M1 = 0
M1=sp.simplify((A1*C1-B1**2)-(dl*B1**2-s**2*C1**2/(1-3*s**2)**2)); assert M1==0
face=sp.simplify((A1*C1-B1**2).subs({dl:1,Wp[2]:0})); assert face==0
# (iv) forced first step
g0={gi:1/N for gi in g}
wf=[sp.factor(sp.simplify((kap[i]*(J*sp.Matrix(P))[i]).subs(g0))) for i in range(3)]
assert sp.simplify(wf[0]-(N-4)**2/N**2)==0 and sp.simplify(wf[1]-8*(N-2)/N**2)==0 and wf[2]==0
w0f=[sp.simplify((kap[i]*(J*sp.Matrix(C))[i]).subs(g0)) for i in range(3)]; assert w0f==[1,0,0]
Xf=[sp.simplify(Xb.subs(g0)) for Xb in X]; print(Xf); assert sp.simplify(Xf[0].det())==0 and Xf[1]==sp.zeros(2,2) and Xf[2][0,0]==0 and all(sp.simplify(v.subs(N,7))>0 for v in (Xf[0][0,0],Xf[0][1,1]))
print("algebra: all identities hold (pre/post weights, kappa, step rule, M1 formula, t=1 face, forced first step)")
