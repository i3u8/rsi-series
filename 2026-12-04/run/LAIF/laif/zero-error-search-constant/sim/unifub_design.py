"""continuum design SOCP with geometric tail: on x = tau/te in [0,1]: w1 = x^2 U, w2 = x^k V, m = 1 - x^p H (Chebyshev in 2x-1);
tail from te: W = W(te) e^{-r (tau-te)} (cost m(te)/r). margins d0, d1 (relative, both blocks)"""
import os,sys,json
for _v in ("RAYON_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[_v]="1"
import numpy as np, cvxpy as cp
from numpy.polynomial import chebyshev as Ch
UNIT=np.pi/4*(1+2**-.5)
def basis(x,n,der=0):
    out=np.zeros((len(x),n+1))
    for j in range(n+1):
        c=np.zeros(n+1); c[j]=1
        if der: c=Ch.chebder(c)*2
        out[:,j]=Ch.chebval(2*x-1,c)
    return out
def design(te=1.2,r=3.6,n=12,k=4,p=6,d0=0.03,d1=0.03,ng=300,v0=1e-3,h0=1e-4,ea=0.0,e0=0.0,hm=1e-3,xmax=1.03,verbose=False):
    X=(np.arange(1,ng+1)/ng)**1.5*xmax
    u=cp.Variable(n+1); v=cp.Variable(n+1); hh=cp.Variable(n+1); c1=cp.Variable(ng,nonneg=True)
    B,dB=basis(X,n),basis(X,n,1)
    U,V,H,Ud,Vd,Hd=B@u,B@v,B@hh,dB@u,dB@v,dB@hh
    mul=cp.multiply
    w0=1-mul(X**p,H)-mul(X**2,U)-mul(X**k,V)
    h=(mul(p*X**(p-1),H)+mul(X**p,Hd))/te
    w0d=(-h*te-(mul(2*X,U)+mul(X**2,Ud))-(mul(k*X**(k-1),V)+mul(X**k,Vd)))/te
    b0s=-w0d/4/X
    b1s=(mul(k*X**(k-1),V)+mul(X**k,Vd)+h*te)/te/4/X**(k-1)
    B0=basis(np.array([0.0]),n)
    Xd=np.linspace(0,1.03,2000)[1:]; Bd,dBd=basis(Xd,n),basis(Xd,n,1); Hdd=Bd@hh
    hd=p*Hdd+mul(Xd,dBd@hh); md=1-mul(Xd**p,Hdd); w0d_=md-mul(Xd**2,Bd@u)-mul(Xd**k,Bd@v)
    extra=[hd>=hm, w0d_>=e0*md, Bd@u>=0, Bd@v>=0]
    cons=[w0>=0, U>=0, V>=0, h>=0, B0@v>=v0, B0@hh>=h0, U-mul(X**(k-4),c1)>=ea*U]+extra
    for i in range(ng):
        cons+=[cp.quad_over_lin(b0s[i],w0[i])*(1+d0) <= 2*(U[i]-X[i]**(k-4)*c1[i])]
        cons+=[cp.quad_over_lin(b1s[i],V[i])*(1+d1) <= c1[i]]
    # tail mode at x in [1, xmax] (unscaled weights); cost uses x = 1
    for xt in np.linspace(1,xmax,7):
        B1=basis(np.array([xt]),n); We1=(xt**2)*(B1@u); We2=(xt**k)*(B1@v); mt=1-(xt**p)*(B1@hh); We0=mt-We1-We2; ct=cp.Variable(nonneg=True)
        cons+=[We0>=e0*mt, (r*r/16)*We0*(1+d0)<=2*(We1-ct), cp.quad_over_lin(r*(We0+We1)/4,We2)*(1+d1)<=ct, We1-ct>=ea*We1]
    me=1-basis(np.array([1.0]),n)@hh
    xs,ws=np.polynomial.legendre.leggauss(100); xq=(xs+1)/2; wq=ws/2*te
    mq=1-mul(xq**p,basis(xq,n)@hh)
    obj=wq@mq+me[0]/r
    pr=cp.Problem(cp.Minimize(obj),cons)
    try: pr.solve(solver="CLARABEL",verbose=verbose)
    except Exception as e: print("fail",e); return None
    print("te %.2f r %.2f n %d k %d p %d d %.3f %.3f: %s ratio %.5f m(te) %.3f"%(te,r,n,k,p,d0,d1,pr.status,pr.value/UNIT,me.value[0]),flush=True)
    return pr.value/UNIT,dict(te=te,r=r,k=k,p=p,n=n,u=u.value.tolist(),v=v.value.tolist(),h=hh.value.tolist())
if __name__=="__main__":
    for te in [1.0,1.2,1.4]:
        for r in [3.0,3.5,4.0]:
            design(te,r)
