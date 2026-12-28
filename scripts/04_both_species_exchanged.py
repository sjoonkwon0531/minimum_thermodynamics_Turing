"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [128] Threshold drive below which the two-extremum comparison excludes every pattern when both species are exchanged

import numpy as np, time, itertools
from scipy.optimize import differential_evolution
# A: kA(X0-x)+R ; B: kB(Y0-y)-R ; R = k(y-x)+g x^m (r y - x); scales: uncatalysed conversion has ratio 1, g absorbed in the x scale -> keep g=1
# U: y on R_A=0, V: y on R_B=0
def Fext(X0,Y0,r):
    # log weights: 0->A X0, A->0 1 ; 0->B Y0, B->0 1 ; A->B routes: 1 and 1/... ; B->A routes: 1 and r with A->B weight 1 each
    a=np.log(X0);b=np.log(Y0);R=np.log(r); up=max(0,R); dn=max(0,-R)   # up: best B->A force; dn: best A->B force
    # there-and-back forces between node pairs (0,A),(0,B),(A,B)
    f=lambda s,t:{(0,1):max(a,b+up),(1,0):max(-a,dn-b),(0,2):max(b,a+dn),(2,0):max(-b,up-a),(1,2):max(dn,-a+b),(2,1):max(up,-b+a)}[(s,t)]
    return max(f(0,1)+f(1,0),f(0,2)+f(2,0),f(1,2)+f(2,1))
def UV(p,m,x):
    kA,kB,k,X0,Y0,r=np.exp(p); c=x**m
    U=(x*(kA+k+c)-kA*X0)/(k+r*c); V=(kB*Y0+x*(k+c))/(kB+k+r*c); return U,V
def lin(p,m):
    X0,Y0=np.exp(p[3]),np.exp(p[4]); x=np.exp(np.linspace(p[3]-12,p[3]+14,3000)); U,V=UV(p,m,x); d=U-V; i=np.where((d[:-1]<0)&(d[1:]>=0))[0]
    if len(i)==0: return 1.
    best=9
    for j in i[:3]:
        lo,hi=np.log(x[j]),np.log(x[j+1])
        for _ in range(45):
            q=(lo+hi)/2; u,v=UV(p,m,np.exp(q))
            if u<v: lo=q
            else: hi=q
        h=1e-5; u1,v1=UV(p,m,np.exp(lo-h)); u2,v2=UV(p,m,np.exp(lo+h)); best=min(best,(np.log(u2/u1)+np.log(v2/v1))/(2*h))
    return best
def nonlocal_(p,m,n=260,sep=.3):
    lx=np.linspace(min(p[3],p[4])-8,max(p[3],p[4])+8,n); x=np.exp(lx); U,V=UV(p,m,x); lu=np.where(U>0,np.log(np.abs(U)+1e-300),-700);lv=np.log(V)
    s=int(np.ceil(sep/(lx[1]-lx[0]))); M1=lv[:,None]-lu[None,:]; M2=lu[:,None]-lv[None,:]   # i=x2, j=x3>i
    Q=np.minimum(M1,M2); return np.triu(Q,s)[np.triu_indices(n,s)].max()
bd=[(-14,10)]*3+[(-6,6)]*2+[(-6,6)]
t0=time.time()
for m in (2,3,4,6):
    B=2*np.log((m+1)/(m-1)); out=[]
    for name,fn,sg in (("local",lin,1),("nonlocal",nonlocal_,-1)):
        best=None
        for sd in (0,1):
            def ob(p):
                F=Fext(*np.exp(p[3:6])); g=sg*fn(p,m)          # need g<=0
                return F+ (60*g+5 if g>0 else 0)
            r=differential_evolution(ob,bd,seed=sd,popsize=12,maxiter=220,tol=1e-8,polish=False)
            if best is None or r.fun<best.fun: best=r
        out.append((name,best.fun,np.round(best.x,2)))
    print("m",m,"onset bound %.4f"%B,out,"t%.0f"%(time.time()-t0),flush=True)


# %% [130] Precise minimum of the drive at which the comparison argument fails, in reduced variables, with a check of the explicit two-cycle

from scipy.optimize import differential_evolution, brentq, minimize
# local fluxes at the uniform state; unknowns: catalysed net affinity Ac, reservoir affinities aA,aB>=0 , uncatalysed conversion share
# net: B->A by cat j_c, by uncat j_u (B->A, affinity Au); steady: total J=j_c+j_u leaves A to X0, enters B from Y0 (J>0)
def cond(z,m):
    Ac,Au,aA,aB,lw=z; w=np.exp(lw)                      # w: backward cat flux; uncat backward flux 1
    ic,oc=w*np.exp(Ac),w; iu,ou=np.exp(Au),1.
    J=ic-oc+iu-ou
    if J<=0 or aA<=0 or aB<=0: return 9,99
    rA=J/(np.exp(aA)-1); GA=ic+iu+rA; GB=ic+iu+J/(np.exp(aB)-1)   # A inflow: conv+reservoir backward ; B outflow: conv+reservoir backward
    sA=m*(ic-oc)/GA; sB=-m*(ic-oc)/GB; cA=(ic+iu)/GA; cB=(oc+ou)/GB
    # forces: node paths 0->B (aB), B->A best max(Ac,Au), A->0 aA, plus A->B best -min(Ac,Au)
    up=max(Ac,Au);dn=-min(Ac,Au)
    a0A,a0B=-aA,aB; best=lambda *q:max(q)
    F=max(best(a0A,a0B+up)+best(aA,dn-aB),best(a0B,a0A+dn)+best(-aB,up+aA),best(dn,aA+aB)+best(up,-aB-aA))
    return (1-sA)/cA+cB+sB,F
t0=time.time(); TH={}
for m in (1.5,2,2.5,3,4,6):
    B=2*np.log((m+1)/(m-1)); best=None
    for sd in range(4):
        def ob(z):
            g,F=cond(z,m); return F+(100*g+3 if g>0 else 0)
        r=differential_evolution(ob,[(-3,6),(-3,6),(1e-4,6),(1e-4,6),(-12,12)],seed=sd,popsize=30,maxiter=3000,tol=1e-12,polish=False,init='sobol')
        if best is None or r.fun<best.fun: best=r
    TH[m]=best.fun; print("m",m,"onset bound %.5f"%B,"comparison fails first at F_ext = %.5f"%best.fun,"ratio %.4f"%(best.fun/B),np.round(best.x,3),"t%.0f"%(time.time()-t0),flush=True)
# pure catalysed, symmetric family: explicit scan
for m in (2,3):
    A=np.linspace(.05,3,600);res=[]
    for Ac in A:
        g=lambda a:(lambda Q,P:(1-m*(P-Q))/P+Q-m*(P-Q))((np.exp(a)-1)/(np.exp(Ac+a)-1),np.exp(Ac)*(np.exp(a)-1)/(np.exp(Ac+a)-1))
        aa=np.linspace(.01,3,600);v=np.array([g(a) for a in aa]);j=np.where(v<=0)[0]
        if len(j): res.append((Ac+2*aa[j[0]],Ac,aa[j[0]]))
    print("symmetric family m",m,min(res))


# %% [132] Targeted search for finite-amplitude patterns inside the window that the comparison argument leaves open

import os,sys,importlib,multiprocessing as mp
wd=os.environ['CS_WORKDIR']; sys.path.insert(0,wd)
src=r'''
from esh_branch import *
def cond(z,m):
    Ac,Au,aA,aB,lw=z; w=np.exp(lw); ic,oc=w*np.exp(Ac),w; iu,ou=np.exp(Au),1.; J=ic-oc+iu-ou
    if J<=0 or aA<=0 or aB<=0: return 9,99,None
    rA=J/(np.exp(aA)-1); rB=J/(np.exp(aB)-1); GA=ic+iu+rA; GB=ic+iu+rB
    sA=m*(ic-oc)/GA; sB=-m*(ic-oc)/GB; up=max(Ac,Au); dn=-min(Ac,Au)
    F=max(max(-aA,aB+up)+max(aA,dn-aB),max(aB,-aA+dn)+max(-aB,up+aA),max(dn,aA+aB)+max(up,-aB-aA))
    return (1-sA)/((ic+iu)/GA)+(oc+ou)/GB+sB,F,(ic,oc,iu,ou,J,rA,rB)
E=[(0,1,{}),(0,2,{}),(1,2,{}),(2,1,{1:2})]
def scan(a):
    z,lam,mu,sd,boost=a; Ac,Au,aA,aB,lw=z; g,F,fl=cond(z,2); ic,oc,iu,ou,J,rA,rB=fl
    x=np.exp(aA); y=x*np.exp(Au); T=Ac-Au; Y0=y*np.exp(aB)          # reservoir of A has activity 1
    kA=J/(x-1); kB=J/(Y0-y); k=ou/x; gc=oc/x**3
    T2=T+boost; w=[kA,kB*np.exp(np.log(Y0)/2),k,gc*np.exp(T/2)]; c=[0,np.log(Y0)/T2,0,1]   # at boost=0 the uniform state is (x,y)
    D=np.array([kA/lam,kB/mu]); q=Net(2,E,np.array(w),c,D,n=64); n=64
    rng=np.random.default_rng(sd); base=q.uni(T2,np.array([x,y])); 
    if base is None: return None
    err=np.abs(np.log(base/np.array([x,y]))).max(); s=(np.arange(n)+.5)/n; conv=0; best=0
    for tr in range(12):
        u=np.zeros((2,n))
        nm=rng.integers(1,5)
        for i in range(2):
            pr=sum(rng.normal()*np.cos(np.pi*j*s+0) for j in range(1,nm+1))
            if tr%3==2: pr=np.sign(pr)
            u[i]=np.log(base[i])+rng.uniform(.2,1.6)*pr/np.abs(pr).max()+rng.normal(0,.2)
        v=u.ravel()
        for it in range(80):
            e=np.exp(v); G,M,_=q.sys(e,T2); B=M*e[None]; sc=1/np.abs(B).max(1)
            try: d=np.linalg.solve(B*sc[:,None],-G*sc)
            except np.linalg.LinAlgError: break
            mx=np.abs(d).max()
            if not np.isfinite(mx): break
            v=v+d*min(1,1/mx)
            if mx<1e-9: conv+=1; best=max(best,np.ptp(v.reshape(2,n),axis=1).max()); break
    return conv,best,err,F
'''
open(wd+'/esh_window.py','w').write(src); import esh_window; importlib.reload(esh_window); from esh_window import cond
rng=np.random.default_rng(11); Z=[]
z0=np.array([.944,-1.041,.804,.238,.272])
while len(Z)<500:
    z=z0+rng.normal(0,[.35,.6,.35,.35,1.5]); 
    if z[2]<=.02 or z[3]<=.02: continue
    g,F,_=cond(z,2)
    if g<=0 and F<2.19: Z.append((z,F))
Fs=np.array([f for _,f in Z]); print("networks in the window:",len(Z),"F_ext range %.3f-%.3f"%(Fs.min(),Fs.max()))
t0=time.time()
with mp.get_context('fork').Pool(2) as pool:
    for boost in (0.,2.):
        jobs=[]
        for i,(z,F) in enumerate(Z):
            r=np.random.default_rng(i); lam=np.exp(r.uniform(1,8)); mu=np.exp(r.uniform(-6,np.log(lam))); jobs.append((z,lam,mu,i,boost))
        o=[q for q in pool.map(esh_window.scan,jobs,chunksize=5) if q]
        print("boost",boost,"networks",len(o),"converged starts",sum(q[0] for q in o),"of",12*len(o),"with nonuniform state",sum(q[1]>1e-4 for q in o),"max uniform-state error %.1e"%max(q[2] for q in o) if boost==0 else "","t%.0f"%(time.time()-t0),flush=True)


# %% [134] Check the steps of the two-exchange theorem on random networks with several routes, and case of ordered decay rates

rng=np.random.default_rng(4); t0=time.time()
def fam(rng,sig):
    # n conversion routes g_e=G_e x^{m_e}; ratios w_e=q/p ; reservoirs X0=1,Y0 ; choose forces so that M*tanh(Fext/4)=sig
    n=rng.integers(1,5); me=np.where(rng.random(n)<.6,rng.choice([-2,-1,1,2,3,.5],n),0.); 
    if np.abs(me).sum()==0: me[0]=rng.choice([1,2,3])
    M=np.abs(me).sum(); T=sig/M
    if T>=1: return None
    F=4*np.arctanh(T); lw=rng.uniform(-1,1,n); lY=rng.uniform(-1,1)
    fo=lambda lw,lY:max([max(0,lY+lw.max())+max(0,-lY-lw.min()), max(lY,-lw.min())+max(-lY,lw.max()), (max(-lw.min(),lY))+max(lw.max(),-lY)])
    s=F/fo(lw,lY); return me,lw*s,lY*s,np.exp(rng.normal(0,3,n)),np.exp(rng.normal(0,3,2)),M,F
def UVg(x,P):
    me,lw,lY,G,k,M,F=P; g=G[:,None]*x[None]**me[:,None]; om=np.exp(lw)[:,None]     # R = sum g (om*y - x)
    a=(g*om).sum(0); b=(g*x).sum(0); return (b+k[0]*(x-1))/a,(b+k[1]*np.exp(lY))/(a+k[1]),b/a
for sig in (.499,.75,.95):
    bad=bU=bc=n=0; mn=9
    for _ in range(20000):
        P=fam(rng,sig)
        if P is None: continue
        me,lw,lY,G,k,M,F=P; Y0=np.exp(lY); x=np.exp(np.linspace(-abs(lY)-abs(lw).max()-.1,abs(lY)+abs(lw).max()+.1,1200)); U,V,h=UVg(x,P)
        if lY<np.log(h[np.argmin(abs(x-1))]): inside=(x<=1)&(h>=Y0)&(U>=Y0)      # flow A->B
        else: inside=(x>=1)&(h<=Y0)&(U<=Y0)
        if inside.sum()<5: continue
        n+=1; lx=np.log(x[inside]); u,v=np.log(U[inside]),np.log(V[inside]); du=np.diff(u)/np.diff(lx); dv=np.diff(v)/np.diff(lx)
        bU+=(du<=0).any(); mm=(du+dv).min(); mn=min(mn,mm); bad+=mm<=0; d=u-v; bc+=(np.diff(np.sign(d))!=0).sum()>1
    print(f"M*tanh(Fext/4)={sig}: networks {n}, U not increasing {bU}, more than one crossing {bc}, product U*V not increasing {bad}, min slope {mn:.4f}  t{time.time()-t0:.0f}",flush=True)


# %% [136] Resolve the exceptions in 50-digit arithmetic and compute the improved constant

from mpmath import mp as MP, mpf, exp as mexp, log as mlog
MP.dps=50
def UVmp(x,P):
    me,lw,lY,G,k,M,F=P; x=mpf(x); g=[mpf(float(a))*x**mpf(float(m)) for a,m in zip(G,me)]; om=[mexp(mpf(float(q))) for q in lw]
    a=sum(gi*o for gi,o in zip(g,om)); b=sum(gi*x for gi in g); k0,k1=mpf(float(k[0])),mpf(float(k[1])); Y=mexp(mpf(float(lY)))
    return (b+k0*(x-1))/a,(b+k1*Y)/(a+k1)
def slopes_mp(x,P):
    h=mpf(10)**-15; u1,v1=UVmp(mpf(x)*(1-h),P); u2,v2=UVmp(mpf(x)*(1+h),P); return mlog(u2/u1)/(2*h),mlog(v2/v1)/(2*h),mlog(sum(UVmp(x,P)[i]*(1,0)[i] for i in (0,1))/UVmp(x,P)[1])
rng=np.random.default_rng(4); exc=[]; tot=0
for sig in (.499,):
    for _ in range(20000):
        P=fam(rng,sig)
        if P is None: continue
        me,lw,lY,G,k,M,F=P; Y0=np.exp(lY); x=np.exp(np.linspace(-abs(lY)-abs(lw).max()-.1,abs(lY)+abs(lw).max()+.1,1200)); U,V,h=UVg(x,P)
        if lY<np.log(h[np.argmin(abs(x-1))]): inside=(x<=1)&(h>=Y0)&(U>=Y0)
        else: inside=(x>=1)&(h<=Y0)&(U<=Y0)
        if inside.sum()<5: continue
        tot+=1; X=x[inside]; d=np.log(U[inside]/V[inside]); du=np.diff(np.log(U[inside]))
        if (du<=0).any() or (np.diff(np.sign(d))!=0).sum()>1: exc.append((P,X,np.abs(d).max(),du.min()))
print("networks",tot,"flagged",len(exc))
for P,X,dm,dn in exc:
    pts=X[np.linspace(0,len(X)-1,40).astype(int)]; r=[slopes_mp(q,P) for q in pts]; sg=[1 if float(q[2])>0 else -1 for q in r]
    print("  max|ln U/V| %.1e  min dlnU step %.1e | 50 digits: min slope U %.4f, min slope of U*V %.4f, sign changes of U-V %d"%(dm,dn,min(float(q[0]) for q in r),min(float(q[0]+q[1]) for q in r),sum(a!=b for a,b in zip(sg,sg[1:]))))
# improved constant for nonnegative orders: 1 - M t + phi(F,M) = 0
def phi(F,M):
    E=np.exp(F); s=np.sqrt((1+M)*E/M); P=(E-s)/(E-1); return P*((1+M)/s-M) if P>0 else 0.
for M in (1.5,2,3,4,6,20):
    f=lambda F:1-M*np.tanh(F/4)+phi(F,M); F2=brentq(f,1e-6,2*np.log((M+1)/(M-1))); B=2*np.log((M+1)/(M-1))
    print("M",M,"proved constant %.4f, simple constant %.4f, onset bound %.4f, ratio %.3f"%(F2,2*np.log((2*M+1)/(2*M-1)),B,F2/B))
# random check of c_B+s_B>=phi and (1-s_A)/c_A>=1-M t for nonnegative orders
rng=np.random.default_rng(8); w1=w2=9;n=0
for _ in range(400000):
    r=rng.integers(1,5); m=np.r_[0,np.where(rng.random(r)<.7,rng.choice([.5,1,2,3],r),0)]; M=m.sum()
    if M==0: continue
    F=rng.uniform(.05,4); O=rng.dirichlet(np.full(r+1,.5))+1e-12; I=O*np.exp(rng.uniform(-F/2,F/2,r+1) if rng.random()<.5 else rng.choice([-F/2,F/2],r+1)); O/=O.sum(); I/=I.sum(); n+=1
    s=(m*(I-O)).sum(); c=I[1:].sum(); w1=min(w1,c+s-phi(F,M)); w2=min(w2,(1-s)/c-(1-M*np.tanh(F/4)))
print("samples",n,"min margin of the two inequalities: %.2e, %.2e"%(w1,w2))

