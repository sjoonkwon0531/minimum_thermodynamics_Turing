"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [74] Test the drive bound inside the published models of Zhang et al. and ter Burg and Zwicker, and in the paper-1 kinetics

import numpy as np
from scipy.optimize import brentq,minimize
# ---- (1) Zhang et al., SI Eqs. (30),(31),(33): critical force W=-ln(b21*k12/(b12*k21))
def Wc(lb12,lk12,d,R1=1.,R2=1.,k21=1.):
    b12,k12=np.exp(lb12),np.exp(lk12)
    best=np.inf
    v2=np.linspace(1e-4,(1/R2)*(1-1e-4),4000);v1=(1-R2*v2)/R1
    b21=(b12*v1*v2**2+k12*v1-k21*v2)/v2**3           # steady state, Eq. (30)
    C=2*b12*v1*v2-3*b21*v2**2-k21-(b12*v2**2+k12)/d   # onset, Eq. (33)
    ok=(b21>0)&(C>0)
    if ok.any(): best=(-np.log(b21[ok]*k12/(b12*k21))).min()
    return best
print("bound 2 ln 3 = %.4f"%(2*np.log(3)))
for d in(1e6,100,25,5,2,1.7,1.2):
    g=min((Wc(a,b,d),a,b) for a in np.linspace(-2,10,49) for b in np.linspace(-9,4,53))
    r=minimize(lambda z:min(Wc(z[0],z[1],d),1e3),g[1:],method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-6)) if np.isfinite(g[0]) else None
    print("d",d,"min critical W over all rates: %s"%("none" if r is None else "%.4f"%r.fun),"formula 2ln[(3d+1)/(d-1)] = %.4f"%(2*np.log((3*d+1)/(d-1))))
rng=np.random.default_rng(1);w=[Wc(rng.uniform(-2,10),rng.uniform(-9,4),np.exp(rng.uniform(.2,9)),rng.uniform(1,3),rng.uniform(1,3)) for _ in range(6000)]
w=np.array(w);print("random R1,R2:",np.isfinite(w).sum(),"patterning, min W %.4f"%w.min())
# ---- (2) ter Burg & Zwicker Eqs. (1)-(3): exact linear stability of the uniform state
def tz(chi,dm,h,Dr,phi0=.2,k=.01):
    def mu(a,i):
        S=1-a-i;return np.log(a/S)+chi*i,np.log(i/S)+chi*a
    def s(a,i):
        m=mu(a,i);return np.array([k*(2*phi0/(1+(i/a)**h)*(np.exp(dm)-np.exp(m[0]))+a*(np.exp(-m[0])-np.exp(dm))),
                                   k*(2*phi0/(1+(i/a)**h)*(np.exp(dm)-np.exp(m[1]))+i*(np.exp(-m[1])-np.exp(dm)))])
    f=lambda p:s(p,p)[0]
    g=np.linspace(1e-3,.499,3000);v=np.array([f(x) for x in g]);j=np.where(np.diff(np.sign(v))!=0)[0]
    out=-np.inf
    for q in j:
        p=brentq(f,g[q],g[q+1]);e=1e-6
        J=np.array([(s(p+e,p)-s(p-e,p))/(2*e),(s(p,p+e)-s(p,p-e))/(2*e)]).T
        S=1-2*p;H=np.array([[1/p+1/S,1/S+chi],[1/S+chi,1/p+1/S]])
        if np.linalg.eigvals(J).real.max()>0: return 9.
        K=np.logspace(-5,1.5,400)
        L=[np.linalg.eigvals(J-x*np.diag([p,Dr*p])@(H+.5*x*np.eye(2))).real.max() for x in K]
        out=max(out,max(L))
    return out
def thr(chi,h,Dr,**kw):
    dms=np.linspace(.02,6,150);v=[tz(chi,x,h,Dr,**kw) for x in dms]
    i=next((n for n,y in enumerate(v) if y>1e-12),None)
    if i in(None,0): return np.nan if i is None else dms[0]
    return brentq(lambda x:np.sign(tz(chi,x,h,Dr,**kw)-1e-12),dms[i-1],dms[i],xtol=1e-3)
print("ter Burg-Zwicker linear threshold in dmu (h=8, D ratio 15, k=.01):",{c:round(thr(c,8,15),3) for c in(0,1,2,3,4)})
print("ideal bound for h=8: dmu > 2 atanh(2/h) = %.3f; D ratio->inf, chi=0: %.3f"%(2*np.arctanh(.25),thr(0,8,1e5)))
print("h=5: bound %.3f thr %.3f | dilute phi0=.002 h=8 D inf thr %.3f"%(2*np.arctanh(.4),thr(0,5,1e5),thr(0,8,1e5,phi0=.002)))
# ---- (3) paper-1 kinetics: activator condition at every delta
al,be,eB,eA=.1,1.2,.1,.02
print("paper 1: delta, a_A,a_B, dR_A/dln a_A, M1=2(P-Q), force F_A, 2 tanh(F_A/4)")
for dl in(1,.5,.1,.05,.0396,.035,.02,.01):
    # R_A+R_B=0 -> b=(al+be-a)/eB
    F=lambda a:dl*(al-a)+a*a*(al+be-a)/eB-eA*a**3
    g=np.linspace(1e-4,1.2999,200000);v=F(g);j=np.where(np.diff(np.sign(v))!=0)[0]
    for q in j:
        a=brentq(F,g[q],g[q+1]);b=(al+be-a)/eB
        P=np.array([dl*al,a*a*b]);Q=np.array([dl*a,eA*a**3]);M1=2*(P[1]/P.sum()-Q[1]/Q.sum())
        FA=np.log((b/eA)/al);dR=2*a*a*b-dl*a-3*eA*a**3
        print("%.4f a %.4f b %.3f dR %.3e M1 %.4f F_A %.3f bound %.4f"%(dl,a,b,dR,M1,FA,2*np.tanh(FA/4)))


# %% [76] Random test of the drive bound for stationary Turing onset at any strength of non-conservation

import time
rng=np.random.default_rng(5);t0=time.time()
n=4000000;tot=0;viol=0;tight=9.;chi_n=0;src=0;Fmin=9
for rep in range(6):
    a=np.exp(rng.normal(0,1.5,n));b=np.exp(rng.normal(0,1.5,n))
    # species X in {A,B}: own reservoir routes 1,2 (targets T1,T2) and two interconversion routes 3,4 shared by both
    m=rng.uniform(0,4,(4,n))*(rng.random((4,n))<.6);k=rng.uniform(0,4,(4,n))*(rng.random((4,n))<.3)   # orders in a_A, a_B
    # conversion j=3,4: rate w(b*e^{u}-a*e^{-u}) ; A-source w1(T1-a) ; B-source w2(T2-b)
    u3,u4=rng.uniform(-3,3,(2,n));w1,w2,w3,w4=np.exp(rng.normal(0,2,(4,n)))
    f3=w3*(b*np.exp(u3)-a*np.exp(-u3));f4=w4*(b*np.exp(u4)-a*np.exp(-u4));f=f3+f4
    TA=a-f/w1;TB=b+f/w2                     # reservoir targets fixed by steady state
    ok=(TA>0)&(TB>0)
    a,b,m,k,u3,u4,w1,w2,w3,w4,f3,f4,TA,TB=[z[...,ok] for z in(a,b,m,k,u3,u4,w1,w2,w3,w4,f3,f4,TA,TB)]
    sA=w1*(TA-a);sB=w2*(TB-b)
    dfa=m[2]*f3+m[3]*f4-a*(w3*np.exp(-u3)+w4*np.exp(-u4));dfb=k[2]*f3+k[3]*f4+b*(w3*np.exp(u3)+w4*np.exp(u4))
    JAA=m[0]*sA-w1*a+dfa;JAB=k[0]*sA+dfb;JBA=m[1]*sB-dfa;JBB=k[1]*sB-w2*b-dfb
    det=JAA*JBB-JAB*JBA
    d=np.exp(rng.uniform(np.log(1e-3),np.log(1e3),a.size))
    # ideal or interacting stable free energy: phi=a*S.., H>0 ; stationary onset independent of H; uniform state stable (ideal case)
    pa=.3*a/(1+a+b);pb=.3*b/(1+a+b)
    tr=JAA/pa+JBB/pb
    q=d*pb*JAA+pa*JBB
    tur=(det>0)&(tr<0)&(q>0)&(q*q>4*d*pa*pb*det)
    # allowed drive: for whichever species self-amplifies
    def bound(J,x,T,orders,tg3,tg4,sel):
        F=np.log(np.maximum.reduce([T,tg3,tg4])/np.minimum.reduce([T,tg3,tg4]));D=orders.max(0)-orders.min(0);return D*np.tanh(F/4),F
    zA,FA=bound(JAA,a,TA,m[[0,2,3]],b*np.exp(2*u3),b*np.exp(2*u4),0)
    zB,FB=bound(JBB,b,TB,k[[1,2,3]],a*np.exp(-2*u3),a*np.exp(-2*u4),0)
    act=np.where(JAA>0,zA,-1);act2=np.where(JBB>0,zB,-1);z=np.maximum(act,act2)[tur]
    tot+=tur.sum();viol+=(z<=1).sum()
    if z.size:tight=min(tight,z.min())
print("stationary Turing cases",tot,"violations",viol,"smallest D tanh(F/4) %.4f"%tight,"t%.0f"%(time.time()-t0))

