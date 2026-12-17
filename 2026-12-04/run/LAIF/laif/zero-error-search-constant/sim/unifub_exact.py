"""independent exact check at square N: the ansatz primal point (steps t < T, then tail steps) satisfies the program of
findall2.py exactly: X_b = sum_q g_q B_q (g solved exactly), C_t = g Sp, C_{t+1} = g Sm - d e2, blocks PSD, J C_{t+1} >= 0"""
import os, sys, json
from fractions import Fraction as Fr
from math import isqrt
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, findall2 as F, unifub_conds as conds
def solve(M,b):
    n=len(M); A=[list(r)+[bb] for r,bb in zip(M,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]!=0); A[c],A[p]=A[p],A[c]
        for i in range(n):
            if i!=c and A[i][c]!=0:
                f=A[i][c]/A[c][c]; A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
def run(A,N,ntail=6):
    n=isqrt(N); assert n*n==N and N>=16
    E={k:(Fr(v) if isinstance(v,float) else v) for k,v in A.items() if k in("te","r","dinf")}
    AF=dict(A); AF.update(E); AF["ITE"]=Fr(A["ite"]); AF["te"]=1/AF["ITE"]; AF["u"]=[Fr(x) for x in A["u"]]; AF["v"]=[Fr(x) for x in A["v"]]; AF["h"]=[Fr(x) for x in A["h"]]
    s=Fr(1,n); s2=s*s; NN=Fr(N)
    blk=F.blocks(N) if N<=200 else F.blocks_poly(N); Sp,Sm=F.sums(N)
    blk=[[[[Fr(int(round(v))) for v in row] for row in B[q]] for q in range(7)] for B in blk]
    Sp=[[Fr(int(v)) for v in r] for r in Sp]; Sm=[[Fr(int(v)) for v in r] for r in Sm]
    J=[[Fr(N-2)*(N-3)/2,2*(N-2),1],[-(N-3),N-4,1],[1,-2,1]]
    kap=[2*s2*s2/(1-s2),2*s2,(1-3*s2)/(1-s2)]
    Jinv_rows=None
    def CfromW(W):   # lambda_e = w_e / kappa_e, C = J^{-1} lambda
        lam=[W[e]/kap[e] for e in range(3)]; return solve(J,lam)
    # coefficient matrix: X entries (A00,A01,A11,B00,B01,B11,E) as linear maps of g
    idx=[(0,0,0),(0,0,1),(0,1,1),(1,0,0),(1,0,1),(1,1,1),(2,0,0)]
    Mg=[[blk[b][q][i][j] for q in range(7)] for b,i,j in idx]
    te=AF["te"]; T=-(-te//s); T=int(T)
    def Wt(t):
        if t==0: return [Fr(1),Fr(0),Fr(0)],Fr(1)
        return conds.W(AF,t*s,s)
    C=CfromW(Wt(0)[0]); assert C==[1,1,1]
    cost=Fr(0); r=AF["r"]; rho=1-r*s
    WT,mT=Wt(T)
    for t in range(T+ntail):
        if t<=T: Wp,mp=Wt(t)
        else: Wp=[w*rho**(t-T) for w in WT]; mp=mT*rho**(t-T)
        if t<T: Wn,mn=Wt(t+1)
        else: Wn=[w*rho**(t+1-T) for w in WT]; mn=mT*rho**(t+1-T)
        cost+=mp
        assert CfromW(Wp)==C
        if t==0: g=[Fr(1,N)]*7
        else:
            d=mp-mn; b0=(Wp[0]-Wn[0]-kap[0]*d)/(4*s); b1=(Wn[2]+kap[2]*d-Wp[2])/(4*s)
            wh=[(Wp[e]+Wn[e]+kap[e]*d)/2 for e in range(3)]
            dl=AF["dinf"] if t>=T else AF["dinf"]+(1-AF["dinf"])*Fr(1,t)*(1+Fr(1,t))/2
            c1=(1+dl)*(1-3*s2)*b1*b1/wh[2]; a1=(wh[2]-s2*c1/(1-3*s2))/(1-3*s2)
            R=wh[1]-c1-s2*a1; a0=(R-2*s2*wh[0]/(1-2*s2))/((1-2*s2)/2-2*s2*s2/(1-2*s2)); c0=wh[0]-s2*a0
            fa=NN*(NN-1)**2/4; fb=NN-1
            X=[fa*s2*a0,fa*s*b0,fa*c0,fb*s2*a1,fb*s*b1,fb*c1,Fr(0)]
            g=solve(Mg,X)
        Xg=[sum(Mg[i][q]*g[q] for q in range(7)) for i in range(7)]
        for (a,b_,c) in [(Xg[0],Xg[1],Xg[2]),(Xg[3],Xg[4],Xg[5])]:
            assert a>=0 and c>=0 and a*c-b_*b_>=0, ("block not PSD",t)
        assert Xg[6]>=0
        pre=[sum(g[q]*Sp[q][j] for q in range(7)) for j in range(3)]; assert pre==C,("pre",t)
        post=[sum(g[q]*Sm[q][j] for q in range(7)) for j in range(3)]
        Cn=CfromW(Wn); dd=post[2]-Cn[2]
        assert post[0]==Cn[0] and post[1]==Cn[1] and dd>=0, ("post",t)
        lam=[sum(J[e][j]*Cn[j] for j in range(3)) for e in range(3)]; assert min(lam)>=0
        C=Cn
    UNIT=np.pi/4*(1+2**-.5)
    tailcost=mT/(r*s)
    total=sum(Wt(t)[1] for t in range(T))+tailcost
    print("N=%d: exact check passed for t < %d (+%d tail steps); cost = %.6f = %.5f (pi/4) sqrt(N) H_2"%(N,T,ntail,float(total),float(total)/(UNIT*n)),flush=True)
    return total
if __name__=="__main__":
    A=json.load(open(sys.argv[1])); A["dinf"]=float(sys.argv[2]); A["ite"]=A.get("ite",1/A["te"])
    for N in map(int,sys.argv[3:]): run(A,N)
