"""rigorous branch and bound for the N-uniform primal (Theorem 8 of the README): regions A (main steps t >= 2), B (t = 1), C (tail), D (m monotone past te)"""
import sys, os, time, json
import numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from unif_iv import I, dn, up
from unif_verify import AD
import unifub_conds as conds
class Recip:
    """1/z for z > 0; entries whose enclosure is not provably positive are flagged in self.bad"""
    def __init__(s,n): s.bad=np.zeros(n,bool)
    def __call__(s,z):
        if isinstance(z,AD):
            v=z.v; b=v.lo<=0; s.bad|=b; v=I(np.where(b,1.0,v.lo),np.where(b,1.0,v.hi))
            r=v.recip_pos(); r2=r.sq(); return AD(r,-(z.t*r2),-(z.s*r2))
        if isinstance(z,I):
            b=z.lo<=0; s.bad|=b; return I(np.where(b,1.0,z.lo),np.where(b,1.0,z.hi)).recip_pos()
        return 1/z
def fA(A,X,Y,rc): return conds.step(A,X,Y,rc)[0]
def fB(A,X,Y,rc):
    c=conds.step(A,X,Y,rc)[0]; c.pop("M1n"); return c
def fC(A,X,Y,rc):
    W,m=conds.W(A,X,Y); im=rc(m); y=[w*im for w in W]
    c=conds.tail(A,y,Y,rc); c["m"]=m; return c
def fD(A,X,Y,rc): return {"dn":conds.step(A,X,Y,rc)[0]["dn"]}
def enclose(f,A,xl,xh,yl,yh):
    n=len(xl); rc=Recip(n)
    naive=f(A,I(xl,xh),I(yl,yh),rc)
    xc=(xl+xh)/2; yc=(yl+yh)/2
    cen=f(A,I(xc),I(yc),rc)
    box=f(A,AD(I(xl,xh),I(1.0),I(0.0)),AD(I(yl,yh),I(0.0),I(1.0)),rc)
    rx=up(np.maximum(xh-xc,xc-xl)); ry=up(np.maximum(yh-yc,yc-yl)); RX=I(-rx,rx); RY=I(-ry,ry)
    ok=~rc.bad; cx=np.zeros(n); cy=np.zeros(n)
    for k in naive:
        b=box[k]; cf=cen[k]+b.t*RX+b.s*RY
        lo=np.maximum(naive[k].lo,cf.lo); good=lo>0; ok&=good
        cx+=np.where(good,0,np.maximum(np.abs(b.t.lo),np.abs(b.t.hi))*rx); cy+=np.where(good,0,np.maximum(np.abs(b.s.lo),np.abs(b.s.hi))*ry)
    return ok,(cy>cx).astype(int)
def bnb(f,A,xr,yr,nx=64,ny=8,skip=None,maxev=40_000_000,batch=50000,minw=1e-13,name=""):
    xe=np.linspace(*xr,nx+1); ye=np.linspace(*yr,ny+1) if yr[1]>yr[0] else np.array(yr)
    XL,YL=np.meshgrid(xe[:-1],ye[:-1] if len(ye)>2 or yr[1]>yr[0] else ye[:1],indexing='ij')
    XH,YH=np.meshgrid(xe[1:],ye[1:] if len(ye)>2 or yr[1]>yr[0] else ye[1:],indexing='ij')
    stack=[np.stack([XL.ravel(),XH.ravel(),YL.ravel(),YH.ravel()],1)]; nok=0; nev=0; t0=time.time(); nskip=0
    while stack:
        Bx=stack.pop()
        if len(Bx)>batch: stack.append(Bx[batch:]); Bx=Bx[:batch]
        if skip is not None:
            sk=skip(Bx); nskip+=sk.sum(); Bx=Bx[~sk]
            if len(Bx)==0: continue
        xl,xh,yl,yh=Bx.T
        with np.errstate(all="ignore"): ok,dirn=enclose(f,A,xl,xh,yl,yh)
        nev+=len(xl); nok+=ok.sum(); B=Bx[~ok]; dirn=dirn[~ok]
        if nev//500000!=(nev-len(xl))//500000: print('  %s: %d evaluated, %d ok, pending %d, %.0fs'%(name,nev,nok,sum(len(z) for z in stack)+2*len(B),time.time()-t0),flush=True)
        if nev>maxev: return False,"%s: budget exhausted"%name
        if len(B)==0: continue
        xl,xh,yl,yh=B.T
        dirn=np.where(yh-yl<=0,0,dirn)
        wx=(xh-xl); wy=(yh-yl)
        if (np.where(dirn==0,wx,wy)<minw).any():
            i=np.argmin(np.where(dirn==0,wx,wy)); return False,"%s: stuck at x=%.9g y=%.9g"%(name,xl[i],yl[i])
        xm=(xl+xh)/2; ym=(yl+yh)/2
        c1=np.where(dirn[:,None]==0,np.stack([xl,xm,yl,yh],1),np.stack([xl,xh,yl,ym],1))
        c2=np.where(dirn[:,None]==0,np.stack([xm,xh,yl,yh],1),np.stack([xl,xh,ym,yh],1))
        stack.append(np.concatenate([c1,c2]))
    return True,"%s: verified, %d boxes (%d evaluations, %d skipped outside s <= s0), %.0fs"%(name,nok,nev,nskip,time.time()-t0)
def verify(A,s0):
    from fractions import Fraction
    tef=1/Fraction(A["ite"]); te=up(float(tef)); tl=dn(float(tef)); out=[]   # te = 1/ite exactly lies in [tl, te]
    pr=lambda r: (print(r,flush=True), out.append(r))
    skipA=lambda Bx: Bx[:,0]*Bx[:,2]>s0          # tau_lo * sig_lo > s0: no lattice point
    pr(bnb(fA,A,(0.0,te),(0.0,0.5),skip=skipA,name="A main t>=2"))
    pr(bnb(fB,A,(0.0,s0),(1.0,1.0),nx=256,name="B t=1"))
    pr(bnb(fC,A,(tl,up(te+s0)),(0.0,s0),nx=16,name="C tail"))
    pr(bnb(fD,A,(tl,up(te+s0)),(0.0,0.0),nx=64,name="D m monotone on [te, te+s0]"))
    return out
if __name__=="__main__":
    A=json.load(open(sys.argv[1])); A["dinf"]=float(sys.argv[2]); s0=float(sys.argv[3]); A["ite"]=A.get("ite",1/A["te"]); A["ITE"]=I(A["ite"])
    assert 0<s0<=1/8 and A["r"]*s0<1
    res=verify(A,s0); assert all(r[0] for r in res); print('ALL REGIONS VERIFIED')
