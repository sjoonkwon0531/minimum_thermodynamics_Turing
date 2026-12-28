"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [104] Reversible Brusselator: continuation of the pattern branch and its fold, compared with the bound 2 ln 3

import numpy as np, time, os, pickle
# 0 = Dx x'' + e(X0-x) + S,  0 = Dy y'' - S,  S = (y-x) + x^2 (r y - x),  r = exp(A);  one half wavelength, no-flux walls
def model(n):
    h=1/n; Lp=(np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)-2*np.eye(n)); Lp[0,0]=Lp[-1,-1]=-1; Lp/=h*h
    return Lp
def G(u,A,p,Lp):
    n=len(Lp); x,y=u[:n],u[n:]; Dx,Dy,e,X0=np.exp(p); r=np.exp(A); S=(y-x)+x*x*(r*y-x)
    return np.r_[Dx*(Lp@x)+e*(X0-x)+S, Dy*(Lp@y)-S]
def J(u,A,p,Lp):
    n=len(Lp); x,y=u[:n],u[n:]; Dx,Dy,e,X0=np.exp(p); r=np.exp(A)
    Sx=-1+2*x*r*y-3*x*x; Sy=1+r*x*x
    return np.block([[Dx*Lp+np.diag(Sx-e),np.diag(Sy)],[np.diag(-Sx),Dy*Lp-np.diag(Sy)]])
def GA(u,A,p,Lp):
    n=len(Lp); x,y=u[:n],u[n:]; s=x*x*y*np.exp(A); return np.r_[s,-s]
def unif(A,p):
    X=np.exp(p[3]); r=np.exp(A); return X,X*(1+X*X)/(1+r*X*X)
def lindet(A,p,k2):
    Dx,Dy,e,X=np.exp(p); x,y=unif(A,p); r=np.exp(A); Sx=-1+2*x*r*y-3*x*x; Sy=1+r*x*x
    return (Dx*k2+e-Sx)*(Dy*k2+Sy)+Sx*Sy
def onset(p,k2,Amax=12):
    g=np.linspace(.5,Amax,600); d=np.array([lindet(a,p,k2) for a in g]); i=np.where((d[:-1]>0)&(d[1:]<=0))[0]
    if len(i)==0: return None
    lo,hi=g[i[0]],g[i[0]+1]
    for _ in range(60):
        m=(lo+hi)/2
        if lindet(m,p,k2)>0: lo=m
        else: hi=m
    return hi
def branch(p,n=48,steps=400,ds0=.02):
    Lp=model(n); k2=4*n*n*np.sin(np.pi/2/n)**2; Ac=onset(p,k2)
    if Ac is None: return None
    x,y=unif(Ac,p); u=np.r_[np.full(n,x),np.full(n,y)]
    s=np.linalg.svd(J(u,Ac,p,Lp)); phi=s[2][-1]; phi*=np.sign(phi[0])
    sc=np.sqrt(n)*max(x,1e-12); z=np.r_[u,Ac]; t=np.r_[phi,0]; W=np.r_[np.full(2*n,1/sc**2),1.]; t/=np.sqrt((W*t*t).sum())
    ds=ds0; path=[(Ac,0.)]; best=(Ac,z.copy())
    for k in range(steps):
        z1=z+ds*t; ok=False
        for it in range(8):
            g=np.r_[G(z1[:-1],z1[-1],p,Lp),(W*t*(z1-z)).sum()-ds]
            M=np.zeros((2*n+1,2*n+1)); M[:-1,:-1]=J(z1[:-1],z1[-1],p,Lp); M[:-1,-1]=GA(z1[:-1],z1[-1],p,Lp); M[-1]=W*t
            try: dz=np.linalg.solve(M,-g)
            except np.linalg.LinAlgError: break
            z1=z1+dz
            if not np.isfinite(z1).all(): break
            if np.sqrt((W*dz*dz).sum())<1e-9: ok=True; break
        amp=(z1[0]-z1[n-1])/x
        if not ok or amp<=1e-4 or z1[:-1].min()<=0:
            ds/=2
            if ds<1e-6: break
            continue
        tn=np.linalg.solve(M,np.r_[np.zeros(2*n),1]); tn/=np.sqrt((W*tn*tn).sum())
        z,t=z1,tn; path.append((z[-1],amp))
        if z[-1]<best[0]: best=(z[-1],z.copy())
        if it<4: ds=min(ds*1.4,.3)
        if z[-1]>Ac+1.5 or z[-1]>13: break
    return dict(p=p,Ac=Ac,Amin=best[0],z=best[1],path=np.array(path))
t0=time.time(); rng=np.random.default_rng(0); R=[]
while time.time()-t0<75:
    p=np.array([rng.uniform(-9,1),0,rng.uniform(-9,3),rng.uniform(-3,3)]); p[1]=p[0]+rng.uniform(0,10)
    b=branch(p)
    if b: R.append(b)
Ac=np.array([b['Ac'] for b in R]);Am=np.array([b['Amin'] for b in R])
print("branches",len(R),"subcritical",(Am<Ac-1e-3).sum(),"bound",2*np.log(3),"min linear",Ac.min(),"min along branch",Am.min(),"below bound",(Am<2*np.log(3)).sum())
for i in np.argsort(Am)[:6]: print("A_c %.4f A_min %.4f ln p"%(Ac[i],Am[i]),np.round(R[i]['p'],2),"amp at end %.2f"%R[i]['path'][-1,1])
i=np.argmax(Ac-Am); print("largest gap: A_c %.4f A_min %.4f"%(Ac[i],Am[i]),np.round(R[i]['p'],2))
pickle.dump(R,open(os.environ['CS_WORKDIR']+'/.cache/bruss_branches.pkl','wb'))


# %% [108] Same search with the solver in a module so both cores can be used

src=r'''
import os
os.environ['OPENBLAS_NUM_THREADS']='1'; os.environ['OMP_NUM_THREADS']='1'
import numpy as np, itertools, warnings
warnings.filterwarnings('ignore'); np.seterr(all='ignore')
def model(n):
    h=1/n; Lp=(np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)-2*np.eye(n)); Lp[0,0]=Lp[-1,-1]=-1
    return Lp/(h*h)
def Fext(N,E,c):
    n=N+1; lw=np.full((n,n),-np.inf)
    for (s,t,_),ce in zip(E,c): lw[s,t]=max(lw[s,t],ce); lw[t,s]=max(lw[t,s],-ce)
    def best(i,l):
        o=[x for x in range(n) if x not in(i,l)]
        return max(sum(lw[p[k],p[k+1]] for k in range(len(p)-1)) for r in range(len(o)+1) for q in itertools.permutations(o,r) for p in [(i,)+q+(l,)])
    return max(best(i,l)+best(l,i) for i in range(n) for l in range(i+1,n))
class Net:
    # rate_e = w_e prod a^m (e^{c T/2} a_s - e^{-c T/2} a_t); reservoir activity 1; T is the drive in kT
    def __init__(q,N,E,w,c,D,n=32):
        q.N,q.E,q.w,q.c,q.D,q.n=N,E,w,np.array(c,float),D,n; q.L=model(n); q.k2=4*n*n*np.sin(np.pi/2/n)**2; q.I=np.arange(n)
    def R(q,a,T):
        N=q.N; P=a.shape[1]; R=np.zeros((N,P)); J=np.zeros((N,N,P)); RT=np.zeros((N,P)); one=np.ones(P)
        for (s,t,m),w,c in zip(q.E,q.w,q.c):
            g=w*one
            for k,v in m.items(): g=g*a[k-1]**v
            f,b=np.exp(c*T/2),np.exp(-c*T/2); As=a[s-1] if s else one; At=a[t-1] if t else one
            j=g*(f*As-b*At); jT=g*c/2*(f*As+b*At); d=np.zeros((N,P))
            if s: d[s-1]+=g*f
            if t: d[t-1]-=g*b
            for k,v in m.items(): d[k-1]+=v*j/a[k-1]
            for x,sg in ((s,-1),(t,1)):
                if x: R[x-1]+=sg*j; RT[x-1]+=sg*jT; J[x-1]+=sg*d
        return R,J,RT
    def sys(q,u,T):
        a=u.reshape(q.N,q.n); R,J,RT=q.R(a,T); n=q.n; M=np.zeros((q.N*n,q.N*n)); G=np.zeros_like(R)
        for i in range(q.N):
            G[i]=R[i]+q.D[i]*(q.L@a[i])
            for k in range(q.N): M[i*n+q.I,k*n+q.I]=J[i,k]
            M[i*n:(i+1)*n,i*n:(i+1)*n]+=q.D[i]*q.L
        return G.ravel(),M,RT.ravel()
    def uni(q,T,a):
        for _ in range(30):
            R,J,_x=q.R(a[:,None],T); d=np.linalg.solve(J[:,:,0]*a[None],-R[:,0]); d=np.clip(d,-1,1); a=a*np.exp(d)
            if abs(d).max()<1e-11: return a
        return None
    def S(q,a,T):
        J=q.R(a[:,None],T)[1][:,:,0]*a[None]; return np.linalg.det(-(J-np.diag(q.D*q.k2*a))/np.abs(J).max())
    def onset(q,Tmax,nT=120):
        a=np.ones(q.N); prev=None
        for T in np.linspace(0,Tmax,nT):
            b=q.uni(T,a)
            if b is None: return None
            s=q.S(b,T)
            if prev is not None and s<=0:
                lo,hi=prev,T
                for _ in range(45):
                    m=(lo+hi)/2; bm=q.uni(m,a)
                    if bm is None: return None
                    if q.S(bm,m)>0: lo=m
                    else: hi=m
                return hi,q.uni(hi,a)
            prev=T; a=b
        return None
    def branch(q,Tmax,steps=160,path=False):
        o=q.onset(Tmax)
        if o is None or o[1] is None: return None
        Tc,a=o; n=q.n; u=np.repeat(a,n); sc=u*np.sqrt(n*q.N); G,M,_=q.sys(u,Tc)
        v=np.linalg.svd(M*u[None])[2][-1]*u; z=np.r_[u,Tc]; W=np.r_[1/sc**2,1.]; t=np.r_[v,0]; t/=np.sqrt((W*t*t).sum())
        ds=.02; best=(Tc,0.,z); Mx=0; P=[(Tc,0.)]
        for k in range(steps):
            z1=z+ds*t; ok=False
            for it in range(8):
                if z1[:-1].min()<=0: break
                G,M,GT=q.sys(z1[:-1],z1[-1]); B=np.block([[M,GT[:,None]],[(W*t)[None]]]); rhs=-np.r_[G,(W*t*(z1-z)).sum()-ds]
                try: dz=np.linalg.solve(B,rhs)
                except np.linalg.LinAlgError: break
                z1=z1+dz
                if not np.isfinite(z1).all(): break
                if np.sqrt((W*dz*dz).sum())<1e-8: ok=z1[:-1].min()>0; break
            if ok:
                y=z1[:-1].reshape(q.N,n); amp=np.abs(np.log(y[:,0]/y[:,-1])).max(); ok=amp>1e-3
            if not ok:
                ds/=2
                if ds<1e-5: break
                continue
            tn=np.linalg.solve(B,np.r_[np.zeros(n*q.N),1]); t=tn/np.sqrt((W*tn*tn).sum()); z=z1; Mx=max(Mx,amp); P.append((z[-1],amp))
            if z[-1]<best[0]: best=(z[-1],amp,z.copy())
            if it<4: ds=min(ds*1.5,.4)
            if z[-1]>Tc+.6: break
        return (Tc,best[0],best[1],best[2],Mx)+((np.array(P),) if path else ())
def run1(a):
    N,E,c,x,Tmax=a; ne=len(E)
    try: return Net(N,E,np.exp(x[:ne]),c,np.exp(x[ne:ne+N])).branch(Tmax)
    except Exception: return None
'''
wd=os.environ['CS_WORKDIR']; open(wd+'/esh_branch.py','w').write(src)
import sys, importlib, itertools, multiprocessing as mp; sys.path.insert(0,wd); import esh_branch; importlib.reload(esh_branch); from esh_branch import *
BD=2*np.log(3)
def search(name,N,E,cgen,budget,Tmax=9,span=7,seed=0,pool=None,bound=BD):
    rng=np.random.default_rng(seed); ne=len(E); t1=time.time(); recs=[]
    while time.time()-t1<budget:
        jobs=[]; frac=(time.time()-t1)/budget; recs.sort(key=lambda r:r['F']); el=recs[:12]
        for _ in range(64):
            if frac<.35 or not el: x=rng.uniform(-span,span,ne+N); c=cgen(rng)
            else:
                r=el[rng.integers(len(el))]; x=r['x']+rng.normal(0,1.2*(1-frac)+.05,ne+N)*(rng.random(ne+N)<.5); x=np.clip(x,-12,12); c=r['c']
            jobs.append((N,E,c,x,Tmax))
        for j,r in zip(jobs,pool.map(esh_branch.run1,jobs,chunksize=4)):
            if r: k=Fext(N,E,j[2]); recs.append(dict(c=j[2],x=j[3],Tc=r[0],T=r[1],Fc=r[0]*k,F=r[1]*k,k=k,amp=r[2],z=r[3],M=r[4]))
    sub=[r for r in recs if r['F']<r['Fc']-1e-3]; b=min(recs,key=lambda r:r['F']) if recs else None
    if b: print(f"{name:44s} branches {len(recs)} subcritical {len(sub)} bound {bound:.4f} min Fext at onset {min(r['Fc'] for r in recs):.4f} min on branch {b['F']:.4f} (T {b['T']:.4f}, amp {b['amp']:.2f}, onset {b['Fc']:.4f}) below bound {sum(r['F']<bound for r in recs)} t{time.time()-t0:.0f}",flush=True)
    else: print(name,"no branch",flush=True)
    return recs
t0=time.time(); OUT={}
E2=[(0,1,{}),(0,2,{}),(1,2,{}),(2,1,{1:2})]
E3=[(0,1,{}),(0,2,{}),(0,3,{}),(1,2,{}),(2,3,{}),(1,3,{}),(1,2,{3:1}),(2,3,{3:1})]
E3b=E3[:6]+[(1,2,{3:2}),(2,3,{3:1})]
def dump(): pickle.dump({k:[{a:b for a,b in r.items() if a!='z'} for r in v] for k,v in OUT.items()},open(wd+'/.cache/fold_search.pkl','wb'))
with mp.get_context('fork').Pool(2) as pool:
    for key,name,N,E,cg,bud,bd in [('2x',"2 species, X and Y both exchanged",2,E2,lambda g:[0,g.uniform(-2,2),0,1],110,BD),
        ('3a',"3 species, A-B, B-C by C, both fuelled",3,E3,lambda g:[0]*6+[1,1],170,BD),
        ('3s1',"3 species, only A-B fuelled",3,E3,lambda g:[0]*6+[1,0],120,BD),
        ('3s2',"3 species, only B-C fuelled",3,E3,lambda g:[0]*6+[0,1],120,BD),
        ('3b',"3 species, A-B by C^2, B-C by C, both",3,E3b,lambda g:[0]*6+[1,1],170,2*np.log(2))]:
        OUT[key]=search(name,N,E,cg,bud,pool=pool,span=6 if N==3 else 7,bound=bd); dump()


# %% [110] Large-amplitude Newton search below and above the bound, plus summary of subcritical branches

src2=r'''
from esh_branch import *
def newton_scan(a):
    N,E,c,x,T,sd=a; ne=len(E); rng=np.random.default_rng(sd); q=Net(N,E,np.exp(x[:ne]),c,np.exp(x[ne:ne+N]),n=32); n=32; best=0.; conv=0
    base=q.uni(T,np.ones(N))
    if base is None: base=np.ones(N)
    s=(np.arange(n)+.5)/n
    for tr in range(8):
        w=rng.uniform(.05,.4); pr=np.tanh((s-rng.uniform(.2,.8))/w) if tr%2 else np.cos(np.pi*s)
        z=np.concatenate([np.log(base[i])+rng.normal(0,1.5)*pr+rng.normal(0,.3) for i in range(N)])   # log activities
        for it in range(60):
            u=np.exp(z); G,M,_=q.sys(u,T); sc=1/np.abs(M*u[None]).max(1)
            try: d=np.linalg.solve(M*u[None]*sc[:,None],-G*sc)
            except np.linalg.LinAlgError: break
            m=np.abs(d).max()
            if not np.isfinite(m): break
            z=z+d*min(1,1/m)
            if m<1e-9:
                conv+=1; y=z.reshape(N,n); best=max(best,np.ptp(y,axis=1).max()); break
    return conv,best
'''
open(wd+'/esh_newton.py','w').write(src2); import esh_newton; importlib.reload(esh_newton)
for k,v in OUT.items():
    if not v: continue
    sub=[r for r in v if r['F']<.99*r['Fc']]
    print(k,"branches with fold >1% below onset",len(sub),"min T on them %.4f"%min(r['T'] for r in sub),"min T overall %.4f"%min(r['T'] for r in v),"min onset T %.4f"%min(r['Tc'] for r in v),"largest drop %.1f%%"%(100*max(1-r['T']/r['Tc'] for r in v)))
t0=time.time(); rng=np.random.default_rng(3); E1=[(0,1,{}),(1,2,{}),(2,1,{1:2})]
with mp.get_context('fork').Pool(2) as pool:
    for nm,N,E,cg,base in [('one exchange',2,E1,lambda g:[0,0,1],'2x1'),('two exchanges',2,E2,lambda g:[0,g.uniform(-1,1),0,1],'2x'),('3 species',3,E3,lambda g:[0]*6+[1,1],'3a')]:
        for T0,near in ((2.15,1),(4.,1)):
            jobs=[]
            for i in range(300):
                src=OUT.get(base); c=cg(rng)
                if src and i%2: r=src[rng.integers(min(150,len(src)))]; c=r['c']; x=r['x']+rng.normal(0,.5,len(r['x']))
                elif base=='2x1' and i%2: x=np.array([-8.4+rng.normal(),0,0,-8.4,.8])+rng.normal(0,1,5); x[1]=0; x[2]=rng.uniform(-3,2)
                else: x=rng.uniform(-7,7,len(E)+N)
                k=Fext(N,E,c); jobs.append((N,E,c,x,T0/k if (T0<2.2 and N==2) else T0,i))
            o=pool.map(esh_newton.newton_scan,jobs,chunksize=8); conv=sum(a for a,_ in o); pat=sum(b>1e-4 for _,b in o)
            print(f"{nm:14s} drive {T0}: networks 300, converged starts {conv}/2400, networks with a nonuniform stationary state {pat}  t{time.time()-t0:.0f}",flush=True)

