"""normalized step conditions of the N-uniform primal (generic arithmetic: floats, I, AD); tau-power tracked"""
import numpy as np
from math import comb
def cheb(c,y,yp=None):
    """value at y (and divided difference [y,yp] if yp given) of sum c_k T_k"""
    T=[1,y]; v=c[0]+c[1]*y
    if yp is not None: Tp=[1,yp]; D=[0,1]; dd=c[1]
    for k in range(1,len(c)-1):
        T.append(2*(y*T[k])-T[k-1]); v=v+c[k+1]*T[k+1]
        if yp is not None:
            Tp.append(2*(yp*Tp[k])-Tp[k-1]); D.append(2*Tp[k]+2*(y*D[k])-D[k-1]); dd=dd+c[k+1]*D[k+1]
    return (v,dd) if yp is not None else v
def powl(x,n):
    out=[1,x]
    for _ in range(n-1): out.append(out[-1]*x)
    return out
def Bk(sig,k):   # ((1+sig)^k - 1)/sig
    ps=powl(sig,k); return sum(comb(k,j)*ps[j-1] for j in range(1,k+1))
def step(A,tau,sig,recip):
    """returns dict of normalized quantities that must be > 0 (or >= 0 for 'dn'); recip(z) = 1/z for z > 0"""
    k,p=A["k"],A["p"]; u,v,h=A["u"],A["v"],A["h"]; dinf=A["dinf"]; it=A["ITE"]; itp=powl(it,max(k,p))   # it = 1/te (exact object)
    s=sig*tau; s2=s*s; sh=s*it; x=tau*it; y=2*x-1; yp=y+2*sh; ysh=2*sh-1
    Uv,Ud=cheb(u,y,yp); Up=cheb(u,yp); Vv,Vd=cheb(v,y,yp); Vp=cheb(v,yp); Hv,Hd=cheb(h,y,yp); Hp=cheb(h,yp)
    Ud=2*Ud; Vd=2*Vd; Hd=2*Hd      # d/dx
    Us=cheb(u,ysh); Vs=cheb(v,ysh); Hs=cheb(h,ysh)
    ps=powl(sig,max(k,p)); T=powl(tau,p); g=1+sig
    gk=powl(g,max(k,p))
    c1s=8*(1-2*s2)-Us*itp[2]
    w1n=Uv*itp[2]+ps[2]*c1s; w1pn=gk[2]*Up*itp[2]+ps[2]*c1s; dw1n=((2+sig)*Up+tau*Ud*it)*itp[2]
    w2n=(Vv-ps[k]*Vs)*itp[k]; w2pn=(gk[k]*Vp-ps[k]*Vs)*itp[k]; dw2n=(Bk(sig,k)*Vp+tau*Vd*it)*itp[k]
    om=(Hv-ps[p]*Hs)*itp[p]; omp=(gk[p]*Hp-ps[p]*Hs)*itp[p]; dn=(Bk(sig,p)*Hp+tau*Hd*it)*itp[p]
    m=1-T[p]*om; mp=1-T[p]*omp; d=sig*T[p]*dn
    w0=m-T[2]*w1n-T[k]*w2n; w0p=mp-T[2]*w1pn-T[k]*w2pn
    i1=recip(1-s2); i3=recip(1-3*s2); i2=recip(1-2*s2)
    kap0=2*(s2*s2)*i1; kap2=(1-3*s2)*i1
    b0n=((1-kap0)*(T[p-2]*dn)+dw1n+T[k-2]*dw2n)*0.25
    b1n=(dw2n+kap2*(T[p-k]*dn))*0.25
    wh0=(w0+w0p+kap0*d)*0.5; wh1n=(w1n+w1pn+2*ps[2]*d)*0.5; wh2n=(w2n+w2pn+kap2*(sig*(T[p-k]*dn)))*0.5
    dl=dinf+(1-dinf)*(sig*(1+sig))*0.5
    c1n=(1+dl)*(1-3*s2)*(b1n*b1n)*recip(wh2n)
    a1n=(wh2n-ps[2]*c1n*i3)*i3
    M1n=a1n*c1n-b1n*b1n
    Rn=wh1n-T[k-4]*c1n-ps[2]*T[k]*a1n
    D0=(1-2*s2)*0.5-2*(s2*s2)*i2
    a0n=(Rn-2*ps[2]*wh0*i2)*recip(D0)
    c0=wh0-ps[2]*T[4]*a0n
    M0n=a0n*c0-b0n*b0n
    return dict(wh2n=wh2n,a1n=a1n,M1n=M1n,a0n=a0n,c0=c0,M0n=M0n,dn=dn,w0p=w0p,w1pn=w1pn,w2pn=w2pn), dict(m=m,b0n=b0n,b1n=b1n,c1n=c1n,w0=w0)
def W(A,tau,s):
    """unnormalized ansatz weights and mass at tau (tau >= s)"""
    k,p=A["k"],A["p"]; it=A["ITE"]; x=tau*it; sh=s*it
    U=cheb(A["u"],2*x-1); V=cheb(A["v"],2*x-1); H=cheb(A["h"],2*x-1); xp=powl(x,max(k,p)); sp_=powl(sh,max(k,p))
    Us=cheb(A["u"],2*sh-1); Vs=cheb(A["v"],2*sh-1); Hs=cheb(A["h"],2*sh-1)
    w1=xp[2]*U+s*s*(8*(1-2*s*s))-sp_[2]*Us; w2=xp[k]*V-sp_[k]*Vs; m=1-xp[p]*H+sp_[p]*Hs
    return [m-w1-w2,w1,w2],m
def tail(A,y,s,recip):
    """tail step with fractions y (pre), post rho y, rho = 1 - r s"""
    r=A["r"]; dinf=A["dinf"]; s2=s*s
    i1=recip(1-s2); i3=recip(1-3*s2); i2=recip(1-2*s2)
    kap=[2*(s2*s2)*i1,2*s2,(1-3*s2)*i1]
    b0=r*(y[0]-kap[0])*0.25; b1=r*(kap[2]-y[2])*0.25
    wh=[(y[e]*(2-r*s)+kap[e]*(r*s))*0.5 for e in range(3)]
    c1=(1+dinf)*(1-3*s2)*(b1*b1)*recip(wh[2])
    a1=(wh[2]-s2*c1*i3)*i3
    R=wh[1]-c1-s2*a1
    D0=(1-2*s2)*0.5-2*(s2*s2)*i2
    a0=(R-2*s2*wh[0]*i2)*recip(D0); c0=wh[0]-s2*a0
    return dict(rho=1-r*s,a1=a1,M1=a1*c1-b1*b1,a0=a0,c0=c0,M0=a0*c0-b0*b0,y0=y[0],y1=y[1],y2=y[2])
