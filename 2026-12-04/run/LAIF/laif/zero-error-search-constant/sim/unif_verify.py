"""Theorem 7 of the README, step 5 of the proof: rigorous branch and bound that every dual condition of the N-uniform certificate is > 0 on
tau in [0, inf], s in [0, s0].
B&B with centred (first-order Taylor) forms: g(box) in g(centre) + dg/dtau(box)*[-r_t,r_t] + dg/ds(box)*[-r_s,r_s]"""
import numpy as np, json, sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from unif_iv import I, dn, up
class AD:
    """forward-mode derivative in (tau, s) with interval values"""
    __slots__=("v","t","s")
    def __init__(a,v,t,s): a.v,a.t,a.s=v,t,s
    @staticmethod
    def c(x): return x if isinstance(x,AD) else AD(x if isinstance(x,I) else I(x),I(0.0),I(0.0))
    def __add__(a,b): b=AD.c(b); return AD(a.v+b.v,a.t+b.t,a.s+b.s)
    __radd__=__add__
    def __sub__(a,b): b=AD.c(b); return AD(a.v-b.v,a.t-b.t,a.s-b.s)
    def __rsub__(a,b): return AD.c(b)-a
    def __neg__(a): return AD(-a.v,-a.t,-a.s)
    def __mul__(a,b):
        if isinstance(b,(float,int)): return AD(a.v*b,a.t*b,a.s*b)
        b=AD.c(b); return AD(a.v*b.v,a.t*b.v+a.v*b.t,a.s*b.v+a.v*b.s)
    __rmul__=__mul__
    def sq(a): return AD(a.v.sq(),2*(a.v*a.t),2*(a.v*a.s))
    def recip_pos(a):
        r=a.v.recip_pos(); r2=r.sq(); return AD(r,-(a.t*r2),-(a.s*r2))
def conds(C,As,M,ab,K,gam,tau,s):
    """conditions for generic tau, s (I or AD); every quantity polynomial or reciprocal"""
    rs=As*(tau+As).recip_pos(); rsp=As*(tau+s+As).recip_pos()
    rb=ab*(tau+ab).recip_pos(); rbp=ab*(tau+s+ab).recip_pos()
    F=[0.0,0.0,0.0]; D=[0.0,0.0,0.0]
    pw=[1.0]; pwp=[1.0]
    for m in range(1,M+1): pw.append(rs if m==1 else pw[-1]*rs); pwp.append(rsp if m==1 else pwp[-1]*rsp)
    fac=(rs*rsp)*I(As).recip_pos()
    for m in range(1,M+1):
        dd=pwp[m-1]
        for j in range(1,m): dd=dd+pw[j]*pwp[m-1-j]
        dd=fac*dd
        for e in range(3): F[e]=pw[m]*float(C[m-1,e])+F[e]; D[e]=D[e]-dd*float(C[m-1,e])
    u=2*rb-1; up_=2*rbp-1
    T=[1.0,u]; TD=[0.0,1.0]; Tp=[1.0,up_]
    for k in range(1,K):
        T.append(2*(u*T[k])-T[k-1]); Tp.append(2*(up_*Tp[k])-Tp[k-1]); TD.append(2*Tp[k]+2*(u*TD[k])-TD[k-1])
    facb=(rb*rbp)*(2*I(ab).recip_pos())
    for e in range(3):
        for k in range(K+1):
            q=float(C[M+k,e]); F[e]=F[e]+(T[k]*q if k else q)
            if k: D[e]=D[e]-(facb*TD[k])*q
    s2=s.sq(); F2=F[2]-s2*gam
    Dl=D[0]-D[1]; G=F[0]-F[1]; H=F[1]-F2
    a0=(1+D[1])+2*(s2*Dl); c0=(1+D[0])-2*(s2*Dl)
    a1=(1+D[2])+s2*(D[1]-3*D[2]-2); c1=(1+D[1])+s2*(-3*D[1]+D[2]-2)
    det0=a0*c0-2*((1-2*s2)*(s*Dl+2*G).sq())
    det1=a1*c1-(1-3*s2)*(s*(D[1]-D[2])+2*H).sq()
    g11=gam*(1-3*s2)-2*(s2*F[0])-2*((1-s2)*F[1])
    return {"1+d0":1+D[0],"1+d1":1+D[1],"1+d2":1+D[2],"a0":a0,"c0":c0,"det0":det0,"a1":a1,"c1":c1,"det1":det1,"-F2":-F[2],"g11":g11}
def enclose(cert,tl,th,sl,sh):
    """lower bounds of all conditions on the boxes, and the preferred split direction (0 tau, 1 s)"""
    C=np.array(cert["C"]); args=(C,cert["As"],cert["M"],cert["ab"],cert["K"],cert["gam"])
    naive=conds(*args,I(tl,th),I(sl,sh))
    fin=np.isfinite(th); thf=np.where(fin,th,tl+1.0)
    tc=dn((tl+thf)/2); sc=(sl+sh)/2
    cen=conds(*args,I(tc),I(sc))
    box=conds(*args,AD(I(tl,thf),I(1.0),I(0.0)),AD(I(sl,sh),I(0.0),I(1.0)))
    rt=I(-up(np.maximum(thf-tc,tc-tl)),up(np.maximum(thf-tc,tc-tl))); rsv=up(np.maximum(sh-sc,sc-sl)); rsI=I(-rsv,rsv)
    lo={}; ct=0; cs=0
    for k in naive:
        b=box[k]; cf=cen[k]+b.t*rt+b.s*rsI
        lk=np.where(fin,np.maximum(naive[k].lo,cf.lo),naive[k].lo); lo[k]=lk
        bad=lk<=0
        ct=ct+np.where(bad,np.maximum(np.abs(b.t.lo),np.abs(b.t.hi))*rt.hi,0); cs=cs+np.where(bad,np.maximum(np.abs(b.s.lo),np.abs(b.s.hi))*rsI.hi,0)
    return lo,np.where(fin,(cs>ct).astype(int),0)
def bnb(cert,s0,tmax=1e7,batch=100000,maxtotal=30_000_000,verbose=True):
    te=np.concatenate([[0.0],np.geomspace(1e-5,tmax,300),[np.inf]]); se=np.linspace(0,s0,5)
    TL,SL=np.meshgrid(te[:-1],se[:-1],indexing='ij'); TH,SH=np.meshgrid(te[1:],se[1:],indexing='ij')
    stack=[np.stack([TL.ravel(),TH.ravel(),SL.ravel(),SH.ravel()],1)]
    n_ok=0; n_ev=0; t0=time.time(); minw=np.inf
    while stack:
        Bx=stack.pop()
        if len(Bx)>batch: stack.append(Bx[batch:]); Bx=Bx[:batch]
        tl,th,sl,sh=Bx.T
        lo,dirn=enclose(cert,tl,th,sl,sh); n_ev+=len(tl)
        ok=np.all(np.array([v>0 for v in lo.values()]),axis=0); n_ok+=ok.sum()
        B=Bx[~ok]; dirn=dirn[~ok]
        if n_ev>maxtotal: return False,"box budget exhausted (%d evaluated)"%n_ev
        if len(B)==0: continue
        tl,th,sl,sh=B.T
        if ((~np.isfinite(th))&((sh-sl)<1e-6*s0)).any(): return False,"tail box [%g, inf] fails"%tl[~np.isfinite(th)][0]
        wt=np.where(np.isfinite(th),(th-tl)/np.maximum(th,1e-9),1.0); ws=(sh-sl)/s0
        if np.minimum(wt+(tl==0),1)[dirn==0].min(initial=1)<1e-12 or ws[dirn==1].min(initial=1)<1e-12:
            i=np.argmin(np.where(dirn==0,wt,ws)); return False,"stuck near tau=%.6g s=%.6g"%(tl[i],sl[i])
        tm=np.where(np.isfinite(th),np.where(tl>0,np.sqrt(tl*np.where(np.isfinite(th),th,1.0)),th/2),th); sm=(sl+sh)/2
        c1=np.where(dirn[:,None]==0,np.stack([tl,tm,sl,sh],1),np.stack([tl,th,sl,sm],1))
        c2=np.where(dirn[:,None]==0,np.stack([tm,th,sl,sh],1),np.stack([tl,th,sm,sh],1))
        stack.append(np.concatenate([c1,c2]))
        if verbose and n_ev%1000000<batch: print("evaluated %d, ok %d, pending %d, %.0fs"%(n_ev,n_ok,sum(len(x) for x in stack),time.time()-t0),flush=True)
    return True,"verified: %d boxes cover tau in [0, inf], s in [0, %g] (%d evaluations, %.0fs)"%(n_ok,s0,n_ev,time.time()-t0)
if __name__=="__main__":
    cert=json.load(open(sys.argv[1])); s0=float(sys.argv[2]); assert s0<=cert["s0"] and s0*s0<=1/5
    res=bnb(cert,s0); print(res,flush=True); assert res[0]
    from fractions import Fraction as Fr
    ref=np.pi/4*(1+2**-.5); F00=float(sum(Fr(row[0]) for row in cert["C"]))   # exact: rho = 1, T_k(1) = 1 at tau = 0
    print("step 5 of Theorem 7 holds: every N >= %d: E >= %.6f sqrt(N) = %.5f (pi/4) sqrt(N) H_2"%(int(np.ceil(1/s0**2)),np.floor(F00*1e6)/1e6,np.floor(F00/ref*1e5)/1e5))
