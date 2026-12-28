"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [79] Multi-component test: response bound with diffusion as a bath, search for counterexamples, textbook models

import numpy as np, time, itertools
from scipy.optimize import differential_evolution
rng=np.random.default_rng(21)
# species 1..N, node 0 = all reservoirs; activities scaled to 1 at the uniform state.
# edge (s,t): forward flux jp, backward jm, net=jp-jm, affinity ln(jp/jm); orders m[e,i]
def mats(N,E,jp,jm,m):
    J0=np.zeros((N,N));B=np.zeros((N,len(E)))
    for e,(s,t) in enumerate(E):
        for node,sg in((s,-1),(t,1)):
            if node:
                B[node-1,e]+=sg
                if s:J0[node-1,s-1]+=sg*jp[e]
                if t:J0[node-1,t-1]-=sg*jm[e]
    return J0,B*(jp-jm),J0+(B*(jp-jm))@m
def Fpath(N,E,A,e0):
    """largest |sum of affinities| over simple cycles through edge e0, diffusion baths = zero-affinity edges to node 0"""
    adj={i:[] for i in range(N+1)}
    for e,(s,t) in enumerate(E):
        adj[s].append((t,A[e],e));adj[t].append((s,-A[e],e))
    for i in range(1,N+1):adj[0].append((i,0.,-i));adj[i].append((0,0.,-i))
    s,t=E[e0];best=0.
    def dfs(v,seen,acc):
        nonlocal best
        for w,a,e in adj[v]:
            if e==e0:continue
            if w==s:best=max(best,abs(acc+a))
            elif w not in seen:dfs(w,seen|{w},acc+a)
    dfs(t,{t,s},A[e0]);return best
def randnet(N,ncat,rng,orders=(1,2,3)):
    # random connected set of edges incl. at least two reservoir routes; net fluxes from random cycles
    E=[]
    for i in range(1,N+1):
        for _ in range(rng.integers(1,3)):E.append((0,i))
    for i in range(1,N+1):
        for j in range(i+1,N+1):
            for _ in range(rng.integers(0,3)):E.append((i,j))
    ne=len(E);Inc=np.zeros((N,ne))
    for e,(s,t) in enumerate(E):
        if s:Inc[s-1,e]-=1
        Inc[t-1,e]+=1
    u,sv,vt=np.linalg.svd(Inc);ns=vt[np.sum(sv>1e-10):]
    net=ns.T@(rng.normal(size=len(ns))*np.exp(rng.normal(0,1.,len(ns))))
    back=np.exp(rng.normal(-1,2.,ne));jp=back+np.maximum(net,0);jm=back+np.maximum(-net,0)
    m=np.zeros((ne,N))
    for e in rng.choice(ne,min(ncat,ne),replace=False):m[e,rng.integers(N)]=rng.choice(orders)
    return E,jp,jm,m
t0=time.time()
# T1: single-edge response bound including baths
worst=0;nT=0
for _ in range(6000):
    N=int(rng.integers(2,5));E,jp,jm,m=randnet(N,1,rng);J0,Bn,J=mats(N,E,jp,jm,m);A=np.log(jp/jm)
    KD=np.diag(np.exp(rng.uniform(-7,7,N)));R=np.linalg.solve(KD-J0,Bn)
    e=int(rng.integers(len(E)));worst=max(worst,np.abs(R[:,e]).max()/np.tanh(Fpath(N,E,A,e)/4));nT+=1
print("T1 response bound: samples",nT,"max |response|/tanh(F/4) = %.4f"%worst,"t%.0f"%(time.time()-t0))
# T2: stationary Turing onset for N=2..4
for N in(2,3,4):
  for ncat in(1,2,3):
    nt=v=0;mn=9;selfcount=0;t1=time.time();tried=0
    while time.time()-t1<45 and nt<3000:
        E,jp,jm,m=randnet(N,ncat,rng);tried+=1;J0,Bn,J=mats(N,E,jp,jm,m)
        ph=np.exp(rng.normal(0,1,N))
        if np.linalg.eigvals(J/ph).real.max()>=0:continue
        lD=rng.uniform(-6,6,N);D=np.exp(lD)
        # generalized eigenvalues K with det(J-K D)=0, K real >0
        ev=np.linalg.eigvals((J.T/D).T);k=ev[(abs(ev.imag)<1e-9)&(ev.real>1e-9)]
        if not k.size:continue
        nt+=1;A=np.log(jp/jm);M=0;F=0
        for e in np.where(np.abs(m).sum(1)>0)[0]:M+=np.abs(m[e]).sum();F=max(F,Fpath(N,E,A,e))
        z=M*np.tanh(F/4);mn=min(mn,z);v+=z<=1;selfcount+=(np.diag(J)<=0).all()
    print("N",N,"catalysed reactions",ncat,"tried",tried,"Turing",nt,"violations",v,"min M*tanh(F/4) %.3f"%mn,"no self-amplifying species:",selfcount,flush=True)


# %% [81] Minimum drive in reversible Brusselator, Schnakenberg and Gray-Scott models, tightness for higher total order, and full text of Owen et al.

def minF(N,E,mspec,cyc,label,seeds=4,maxiter=400):
    """minimise F over all fluxes subject to: stable without diffusion, stationary instability with some diffusion ratios.
       cyc: basis of steady net fluxes (edge vectors); mspec: dict edge->{species:order}"""
    ne=len(E);m=np.zeros((ne,N))
    for e,dct in mspec.items():
        for sp_,o in dct.items():m[e,sp_-1]=o
    cat=list(mspec);C=np.array(cyc,float);nc=len(C);Mtot=np.abs(m).sum()
    def ev(z):
        net=C.T@(np.exp(z[:nc]));back=np.exp(z[nc:nc+ne]);jp=back+np.maximum(net,0);jm=back+np.maximum(-net,0)
        J0,Bn,J=mats(N,E,jp,jm,m);ph=np.exp(z[nc+ne:nc+ne+N]);kd=np.exp(z[nc+ne+N:])
        F=max(Fpath(N,E,np.log(jp/jm),e) for e in cat)
        s0=np.linalg.eigvals(J/ph).real.max()
        d=np.linalg.det(np.diag(kd)-J)         # <0 : odd number of unstable real modes at finite K
        sc=np.linalg.det(np.diag(kd)-J0)
        pen=0
        if s0>=0:pen+=10+min(s0,50)
        if d/sc>=0:pen+=5+5*min(d/sc,3)
        return F+pen,F,s0,d/sc
    best=None
    bd=[(-3,8)]*nc+[(-14,8)]*ne+[(-7,7)]*N+[(-14,12)]*N
    for s in range(seeds):
        r=differential_evolution(lambda z:ev(z)[0],bd,seed=s,maxiter=maxiter,popsize=12,tol=1e-10,polish=False)
        if best is None or r.fun<best.fun:best=r
    q=ev(best.x);print("%-34s total order %g  min F %.4f  (bound %.4f)  s0 %.1e det ratio %.1e"%(label,Mtot,q[1],2*np.log((Mtot+1)/(Mtot-1)) if Mtot>1 else np.inf,q[2],q[3]),flush=True)
    return q[1]
t0=time.time()
# X=1,Y=2
minF(2,[(0,1),(1,0),(1,2),(2,1)],{3:{1:2}},[[1,1,0,0],[0,0,1,1]],"reversible Brusselator")
minF(2,[(0,1),(1,0),(0,2),(2,1)],{3:{1:2}},[[1,1,0,0],[0,1,1,1]],"reversible Schnakenberg")
minF(2,[(0,2),(1,0),(2,1),(2,0)],{2:{1:2}},[[1,1,1,0],[1,0,0,1]],"reversible Gray-Scott")
print("t%.0f"%(time.time()-t0))
# three species, no single autocatalytic step: X catalyses S->Y? cascade of order-1 steps
minF(3,[(0,3),(3,1),(1,0),(0,1),(1,3),(3,2),(2,0),(2,3)],{1:{2:1},5:{1:1}},[[1,1,1,0,0,0,0,0],[0,1,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,1,0,1]],"mutual catalysis, orders 1+1",seeds=3)
minF(3,[(0,3),(3,1),(1,0),(1,3),(3,2),(2,0),(2,3)],{1:{2:2},4:{1:1}},[[1,1,1,0,0,0,0],[0,1,0,1,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,1,0,1]],"mutual catalysis, orders 2+1",seeds=3)
print("t%.0f"%(time.time()-t0))


# %% [83] Tightness of the N-component bound with several catalysed reactions, onset enforced

import numpy as np, itertools, time, os, json
from scipy.optimize import differential_evolution
# Network: node 0 = reservoir, 1..N species. One uncatalysed edge per pair plus the listed catalysed edges.
# Rates are linear in activities times a catalytic factor; at the steady state the factor is absorbed in w.
def setup(N,cats):
    pairs=[(s,t) for s in range(N+1) for t in range(s+1,N+1)]
    E=pairs+[(c[0],c[1]) for c in cats]
    m=np.zeros((len(E),N))
    for i,c in enumerate(cats):
        for k,v in c[2].items(): m[len(pairs)+i,k-1]=v
    return E,m,list(range(len(pairs),len(E)))
def evaluate(X,N,E,m,ce):
    # X: (n, 2E + N + N)
    n=X.shape[0]; ne=len(E)
    wp=np.exp(X[:,:ne]); wm=np.exp(X[:,ne:2*ne]); k=np.exp(X[:,2*ne:2*ne+N]); mass=np.exp(X[:,2*ne+N:2*ne+2*N])
    L=np.zeros((n,N+1,N+1))
    for e,(s,t) in enumerate(E):
        L[:,s,s]-=wp[:,e]; L[:,t,s]+=wp[:,e]; L[:,t,t]-=wm[:,e]; L[:,s,t]+=wm[:,e]
    a=np.ones((n,N+1)); a[:,1:]=np.linalg.solve(-L[:,1:,1:],L[:,1:,0:1])[:,:,0]
    jp=np.stack([wp[:,e]*a[:,E[e][0]] for e in range(ne)],1); jm=np.stack([wm[:,e]*a[:,E[e][1]] for e in range(ne)],1)
    J0=L[:,1:,1:]*a[:,None,1:]
    C=np.zeros((n,N,N))
    for e in ce:
        s,t=E[e]; j=(jp[:,e]-jm[:,e])[:,None]*m[e][None]
        if s>0: C[:,s-1]-=j
        if t>0: C[:,t-1]+=j
    KD=np.zeros((n,N,N)); KD[:,range(N),range(N)]=k
    W=np.linalg.solve(KD-J0,C); ev=np.linalg.eigvals(W)
    lam=np.where(abs(ev.imag)<1e-9,ev.real,-9).max(1)
    A=(J0+C)/mass[:,:,None]; sv=np.linalg.eigvals(A).real.max(1)/np.abs(A).max((1,2))
    lr=np.log(jp/jm); G=np.full((n,N+1,N+1),-50.)
    for i in range(1,N+1): G[:,0,i]=G[:,i,0]=0.   # diffusion acts as a bath edge of zero affinity
    for e,(s,t) in enumerate(E):
        G[:,s,t]=np.maximum(G[:,s,t],lr[:,e]); G[:,t,s]=np.maximum(G[:,t,s],-lr[:,e])
    F=np.zeros(n)
    for e in ce:
        s,t=E[e]; oth=[x for x in range(N+1) if x not in(s,t)]
        for r in range(len(oth)+1):
            for p in itertools.permutations(oth,r):
                q=(t,)+p+(s,); f=lr[:,e]+sum(G[:,q[i],q[i+1]] for i in range(len(q)-1)); F=np.maximum(F,f)
                q=(s,)+p+(t,); f=-lr[:,e]+sum(G[:,q[i],q[i+1]] for i in range(len(q)-1)); F=np.maximum(F,f)
    return F,lam,sv
def minF(name,N,cats,seeds=(1,2),maxiter=1500,turing=True):
    E,m,ce=setup(N,cats); M=np.abs(m).sum(); b=2*np.log((M+1)/(M-1)); nd=2*len(E)+2*N
    def obj(x):
        X=x.T if x.ndim==2 else x[None]
        F,lam,sv=evaluate(X,N,E,m,ce)
        o=F+60*np.maximum(0,1-lam)
        if turing: o=o+np.where(sv>0,20+20*sv,0)
        return o if x.ndim==2 else o[0]
    best=None
    for sd in seeds:
        r=differential_evolution(obj,[(-12,12)]*nd,popsize=8,maxiter=maxiter,seed=sd,vectorized=True,updating='deferred',tol=1e-9,mutation=(.4,.9),recombination=.9,polish=False)
        if best is None or r.fun<best.fun: best=r
    F,lam,sv=evaluate(best.x[None],N,E,m,ce)
    print(f"{name:46s} order {M:g} minF {F[0]:.4f} bound {b:.4f} lambda {lam[0]:.6f} stab {sv[0]:.2e} M*tanh {M*np.tanh(F[0]/4):.4f} t{time.time()-t0:.0f}",flush=True)
    return dict(name=name,N=N,M=float(M),F=float(F[0]),bound=float(b),lam=float(lam[0]),stab=float(sv[0]),x=best.x.tolist())
t0=time.time(); res=[]
res.append(minF("control: 0->A by A^2, N=2",2,[(0,1,{1:2})]))
res.append(minF("series 0->A->B, both by B (1+1)",2,[(0,1,{2:1}),(1,2,{2:1})]))
res.append(minF("  same, uniform state allowed unstable",2,[(0,1,{2:1}),(1,2,{2:1})],turing=False))
res.append(minF("mutual: 0->A by B, 0->B by A (1+1)",2,[(0,1,{2:1}),(0,2,{1:1})]))
os.makedirs(os.environ['CS_WORKDIR']+'/.cache',exist_ok=True)
json.dump(res,open(os.environ['CS_WORKDIR']+'/.cache/tight1.json','w'))


# %% [85] All three-species placements of two first-order catalysed reactions, and strict-stability checks

def minF2(name,N,cats,seeds=(1,2,3),maxiter=2500,strict=1e-3,pop=8,quiet=False):
    E,m,ce=setup(N,cats); M=np.abs(m).sum(); D=np.abs(m).sum(0).max(); b=2*np.log((M+1)/(M-1)); nd=2*len(E)+2*N
    def obj(x):
        X=x.T if x.ndim==2 else x[None]
        F,lam,sv=evaluate(X,N,E,m,ce)
        o=F+400*np.maximum(0,1-lam)+np.where(sv>-strict,20+20*np.maximum(sv+strict,0),0)
        return o if x.ndim==2 else o[0]
    best=None
    for sd in seeds:
        r=differential_evolution(obj,[(-14,14)]*nd,popsize=pop,maxiter=maxiter,seed=sd,vectorized=True,updating='deferred',tol=1e-9,mutation=(.4,.9),recombination=.9,polish=False)
        if best is None or r.fun<best.fun: best=r
    F,lam,sv=evaluate(best.x[None],N,E,m,ce)
    ok=lam[0]>1-1e-4 and sv[0]<=-strict*.99
    if not quiet: print(f"{name:44s} order {M:g} per-species {D:g} minF {F[0]:.4f} bound {b:.4f} feasible {ok} lambda {lam[0]:.5f} stab {sv[0]:.1e} t{time.time()-t0:.0f}",flush=True)
    return dict(name=name,N=N,cats=str(cats),M=float(M),D=float(D),F=float(F[0]),bound=float(b),ok=bool(ok),lam=float(lam[0]),stab=float(sv[0]),x=best.x.tolist())
t0=time.time(); R=[]
R.append(minF2("series 0-A-B both by B, N=2, strict",2,[(0,1,{2:1}),(1,2,{2:1})]))
R.append(minF2("0-A by B^2, A-B by B, N=2, strict",2,[(0,1,{2:2}),(1,2,{2:1})]))
R.append(minF2("three in series by C, N=3, strict",3,[(0,1,{3:1}),(1,2,{3:1}),(2,3,{3:1})]))
# all placements in N=3 of e1 catalysed by species 1 and e2 by species 2 (each order 1)
prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
for p in prs:
    for q in prs:
        R.append(minF2(f"N=3 {p} by 1, {q} by 2",3,[(p[0],p[1],{1:1}),(q[0],q[1],{2:1})],seeds=(1,),maxiter=1500))
        if time.time()-t0>900: break
json.dump(R,open(os.environ['CS_WORKDIR']+'/.cache/tight2.json','w'))


# %% [87] Tight onset constraint, infimum for mixed catalysts, and independent dispersion check with explicit rate laws

def minF3(name,N,cats,strict,seeds=(1,2),maxiter=5000,pop=10,quiet=False):
    E,m,ce=setup(N,cats); M=np.abs(m).sum(); b=2*np.log((M+1)/(M-1)); nd=2*len(E)+2*N
    def obj(x):
        X=x.T if x.ndim==2 else x[None]
        F,lam,sv=evaluate(X,N,E,m,ce)
        bad=np.maximum(0,1.0001-lam)
        o=np.where(bad>0,30+30*np.minimum(bad,1),F)+np.where(sv>-strict,20+20*np.maximum(sv+strict,0),0)
        return o if x.ndim==2 else o[0]
    best=None
    for sd in seeds:
        r=differential_evolution(obj,[(-14,14)]*nd,popsize=pop,maxiter=maxiter,seed=sd,vectorized=True,updating='deferred',tol=1e-10,mutation=(.4,.9),recombination=.9,polish=False)
        if best is None or r.fun<best.fun: best=r
    F,lam,sv=evaluate(best.x[None],N,E,m,ce); ok=lam[0]>1 and sv[0]<=-strict*.999
    if not quiet: print(f"{name:40s} strict {strict:g} order {M:g} minF {F[0] if ok else np.nan:.4f} bound {b:.4f} feasible {ok} t{time.time()-t0:.0f}",flush=True)
    return dict(name=name,N=N,cats=cats,M=float(M),F=float(F[0]),bound=float(b),ok=bool(ok),stab=float(sv[0]),x=best.x)
def dispersion(d):
    # independent check: explicit rate laws, numerical Jacobian, growth rate against wavenumber
    N=d['N'];E,m,ce=setup(N,d['cats']);x=d['x'];ne=len(E)
    wp=np.exp(x[:ne]);wm=np.exp(x[ne:2*ne]);k=np.exp(x[2*ne:2*ne+N]);mass=np.exp(x[2*ne+N:])
    L=np.zeros((N+1,N+1))
    for e,(s,t) in enumerate(E): L[s,s]-=wp[e];L[t,s]+=wp[e];L[t,t]-=wm[e];L[s,t]+=wm[e]
    a0=np.ones(N+1);a0[1:]=np.linalg.solve(-L[1:,1:],L[1:,0])
    from mpmath import mp,mpf,matrix,eig; mp.dps=40
    al=[mpf(float(v)) for v in a0]
    def rhs(c):   # c_i = mass_i * a_i / a0_i , ideal species
        a=[mpf(1)]+[c[i]*al[i+1]/mpf(float(mass[i])) for i in range(N)]; f=[mpf(0)]*N
        for e,(s,t) in enumerate(E):
            g=mpf(1)
            for i in range(N):
                if m[e][i]: g*=(a[i+1]/al[i+1])**int(m[e][i])
            j=g*(mpf(float(wp[e]))*a[s]-mpf(float(wm[e]))*a[t])
            if s: f[s-1]-=j
            if t: f[t-1]+=j
        return f
    c0=[mpf(float(v)) for v in mass]; f0=rhs(c0); J=matrix(N,N)
    for q in range(N):
        h=c0[q]*mpf(10)**-15; cp=list(c0);cp[q]+=h;cm=list(c0);cm[q]-=h; fp,fm=rhs(cp),rhs(cm)
        for p in range(N): J[p,q]=(fp[p]-fm[p])/(2*h)
    out=[]
    for K in [0]+list(np.logspace(-4,4,33)):
        A=J.copy()
        for i in range(N): A[i,i]-=mpf(float(K*k[i]/mass[i]))
        ev=eig(A,left=False,right=False); out.append((K,max(float(z.real) for z in ev)))
    return out
t0=time.time(); S=[]
for st in (1e-3,1e-6,1e-9):
    S.append(minF3("series both by B, N=2",2,[(0,1,{2:1}),(1,2,{2:1})],st))
for st in (1e-3,1e-6,1e-9):
    S.append(minF3("N=3: 0-C by A, B-C by B",3,[(0,3,{1:1}),(2,3,{2:1})],st))
S.append(minF3("N=3: three in series by C",3,[(0,1,{3:1}),(1,2,{3:1}),(2,3,{3:1})],1e-6))
S.append(minF3("N=2 mutual 1+1",2,[(0,1,{2:1}),(0,2,{1:1})],1e-9,seeds=(1,2,3,4)))
for d in (S[1],S[4]):
    if d['ok']:
        z=dispersion(d); g0=z[0][1]; gm=max(z[1:],key=lambda q:q[1]); print(d['name'],"growth at K=0 %.3e, max %.3e at K=%.3g"%(g0,gm[1],gm[0]))
import pickle; pickle.dump(S,open(os.environ['CS_WORKDIR']+'/.cache/tight3.pkl','wb')); print('t',time.time()-t0)


# %% [89] Two-stage optimisation: soft penalty, then feasible-first refinement; dispersion check

def refine(name,N,cats,strict,seeds=(1,2,3),pop=10,it=3000,quiet=False):
    E,m,ce=setup(N,cats); M=np.abs(m).sum(); b=2*np.log((M+1)/(M-1)); nd=2*len(E)+2*N; best=None
    def obj(x):
        X=x.T if x.ndim==2 else x[None]
        F,lam,sv=evaluate(X,N,E,m,ce)
        v=np.maximum(0,1.0001-lam)+np.maximum(0,sv+strict)
        o=np.where(v>0,100+100*v,F)
        return o if x.ndim==2 else o[0]
    for sd in seeds:
        d=minF2(name,N,cats,seeds=(sd,),strict=max(strict,1e-6),quiet=True,maxiter=1500); x=np.array(d['x']); rng=np.random.default_rng(sd)
        for rep in range(4):
            init=np.clip(x+rng.normal(0,[1.5,.5,.2,.5][rep],(pop*nd,nd))*(rng.random((pop*nd,nd))<.5),-18,18); init[0]=x
            r=differential_evolution(obj,[(-18,18)]*nd,init=init,maxiter=it//4,seed=sd+rep,vectorized=True,updating='deferred',tol=1e-12,mutation=(.3,.8),recombination=.8,polish=False); x=r.x
        if best is None or r.fun<best.fun: best=r
    F,lam,sv=evaluate(best.x[None],N,E,m,ce); ok=best.fun<100
    if not quiet: print(f"{name:34s} strict {strict:g} order {M:g} minF {F[0] if ok else np.nan:.4f} bound {b:.4f} feasible {ok} lam {lam[0]:.5f} t{time.time()-t0:.0f}",flush=True)
    return dict(name=name,N=N,cats=cats,M=float(M),F=float(F[0]),bound=float(b),ok=bool(ok),lam=float(lam[0]),stab=float(sv[0]),x=best.x)
t0=time.time(); S=[]
def chk(d):
    if d['ok']:
        z=dispersion(d); gm=max(z[1:],key=lambda q:q[1]); print("     explicit rate laws: growth at K=0 %.2e, max %.2e at K=%.3g, at largest K %.2e"%(z[0][1],gm[1],gm[0],z[-1][1]),flush=True)
for st in (1e-3,1e-5,1e-7):
    S.append(refine("N=2: 0-A by B, A-B by B",2,[(0,1,{2:1}),(1,2,{2:1})],st)); chk(S[-1])
for st in (1e-3,1e-5,1e-7):
    S.append(refine("N=3: 0-C by A, B-C by B",3,[(0,3,{1:1}),(2,3,{2:1})],st)); chk(S[-1])
S.append(refine("N=3: 0-A-B-C all by C",3,[(0,1,{3:1}),(1,2,{3:1}),(2,3,{3:1})],1e-7)); chk(S[-1])
S.append(refine("N=2 mutual: 0-A by B, 0-B by A",2,[(0,1,{2:1}),(0,2,{1:1})],1e-7)); chk(S[-1])
import pickle; pickle.dump(S,open(os.environ['CS_WORKDIR']+'/.cache/tight3.pkl','wb')); print('t',time.time()-t0)


# %% [91] Minimise the drive starting from genuine Turing cases found by random sampling

def feas_min(name,N,cats,turing=True,seeds=(1,2),nsamp=400000,it=2500,strict=1e-7,maxt=70):
    E,m,ce=setup(N,cats); M=np.abs(m).sum(); b=2*np.log((M+1)/(M-1)) if M>1 else np.inf; nd=2*len(E)+2*N; best=None; tot=0;nf=0
    def viol(X):
        F,lam,sv=evaluate(X,N,E,m,ce); v=np.maximum(0,1.0001-lam)
        if turing: v=v+np.maximum(0,sv+strict)
        return F,v,lam,sv
    def obj(x):
        X=x.T if x.ndim==2 else x[None]
        F,v,lam,sv=viol(X); o=np.where(v>0,100+100*v,F); o=np.where(np.isfinite(o),o,1e6)
        return o if x.ndim==2 else o[0]
    t1=time.time()
    for sd in seeds:
        rng=np.random.default_rng(sd); pool=[]; n=0
        while n<nsamp and time.time()-t1<maxt:
            X=rng.uniform(-9,9,(20000,nd)); F,v,_,_=viol(X); ok=(v==0)&np.isfinite(F); n+=20000
            if ok.any(): pool.append(np.c_[F[ok],X[ok]])
        tot+=n
        if not pool: continue
        P=np.concatenate(pool); nf+=len(P); P=P[np.argsort(P[:,0])][:10*nd,1:]
        while len(P)<10*nd: P=np.r_[P,P+rng.normal(0,.1,P.shape)]
        r=differential_evolution(obj,[(-18,18)]*nd,init=P[:10*nd],maxiter=it,seed=sd,vectorized=True,updating='deferred',tol=1e-12,mutation=(.4,.9),recombination=.9,polish=False)
        if best is None or r.fun<best.fun: best=r
    if best is None or best.fun>99:
        print(f"{name:36s} order {M:g} NO {'Turing' if turing else 'uniform'} case in {tot} samples t{time.time()-t0:.0f}",flush=True); return dict(name=name,N=N,cats=cats,M=float(M),ok=False,tot=tot)
    F,v,lam,sv=viol(best.x[None])
    print(f"{name:36s} order {M:g} minF {F[0]:.4f} bound {b:.4f} ratio M*tanh {M*np.tanh(F[0]/4):.4f} (cases {nf}/{tot}) t{time.time()-t0:.0f}",flush=True)
    d=dict(name=name,N=N,cats=cats,M=float(M),F=float(F[0]),bound=float(b),ok=True,lam=float(lam[0]),stab=float(sv[0]),x=best.x); 
    return d
t0=time.time(); S=[]
def go(*a,**k):
    S.append(feas_min(*a,**k))
    if S[-1]['ok'] and k.get('turing',True): chk(S[-1])
go("control 0-A by A^2, N=2",2,[(0,1,{1:2})])
go("0-A by B, A-B by B, N=2",2,[(0,1,{2:1}),(1,2,{2:1})])
go("0-B by B, A-B by B, N=2",2,[(0,2,{2:1}),(1,2,{2:1})])
go("mutual 0-A by B, 0-B by A, N=2",2,[(0,1,{2:1}),(0,2,{1:1})])
go("0-C by A, B-C by B, N=3",3,[(0,3,{1:1}),(2,3,{2:1})])
go("0-A-B-C all by C, N=3",3,[(0,1,{3:1}),(1,2,{3:1}),(2,3,{3:1})],it=1500)
go("0-A-B both by C, N=3",3,[(0,1,{3:1}),(1,2,{3:1})],it=1500)
go("A-B, B-C both by C, N=3",3,[(1,2,{3:1}),(2,3,{3:1})],it=1500)
import pickle; pickle.dump(S,open(os.environ['CS_WORKDIR']+'/.cache/tight4.pkl','wb')); print('t',time.time()-t0)


# %% [93] Order-3 tightness with four species, and distinct catalysts each of first order

t0=time.time(); S=[]
go("A-B, B-C, C-D all by D, N=4",4,[(1,2,{4:1}),(2,3,{4:1}),(3,4,{4:1})],it=2500,maxt=60)
go("A-B by C^2, B-C by C, N=3",3,[(1,2,{3:2}),(2,3,{3:1})],it=2500)
# two first-order reactions with different catalysts, both between internal species
seen=set()
for p in [(1,2),(1,3),(2,3)]:
    for q in [(1,2),(1,3),(2,3)]:
        for x,y in itertools.permutations((1,2,3),2):
            key=min(str(sorted([(tuple(sorted((g[p[0]],g[p[1]]))),g[x]),(tuple(sorted((g[q[0]],g[q[1]]))),g[y])])) for g in [dict(zip((1,2,3),pp)) for pp in itertools.permutations((1,2,3))])
            if key in seen: continue
            seen.add(key); go(f"{p} by {x}, {q} by {y}, N=3",3,[(p[0],p[1],{x:1}),(q[0],q[1],{y:1})],seeds=(1,),it=1500,nsamp=1000000)
for c in ([(1,3,{3:1}),(2,4,{4:1})],[(1,3,{4:1}),(2,4,{3:1})],[(1,2,{3:1}),(2,3,{4:1})],[(1,2,{4:1}),(2,3,{3:1})],[(1,2,{3:1}),(2,4,{4:1})]):
    go(f"N=4 {c}",4,c,seeds=(1,),it=1500,nsamp=1000000,maxt=60)
import pickle; pickle.dump(S,open(os.environ['CS_WORKDIR']+'/.cache/tight5.pkl','wb')); print('t',time.time()-t0)


# %% [95] Link path force F to external affinities: test F <= largest there-and-back force; one fuelled reaction case

def simple_paths(n,i,l):
    oth=[x for x in range(n) if x not in(i,l)]
    for r in range(len(oth)+1):
        for p in itertools.permutations(oth,r): yield (i,)+p+(l,)
def path_force_test(N,nets,rng,single):
    # node 0 reservoir; edges: detailed-balanced pairs plus driven edges. returns max F/Fext and max F/A
    worst=0; worstA=0; bad=0
    for _ in range(nets):
        mu=rng.normal(0,3,N+1); n=N+1; E=[]
        for s in range(n):
            for t in range(s+1,n):
                if rng.random()<.75: b=rng.normal(0,5); E.append((s,t,b+mu[s],b+mu[t],0.))
        nd=1 if single else 2
        for _ in range(nd):
            s,t=rng.choice(n,2,replace=False); b=rng.normal(0,5); A=rng.uniform(.2,10); E.append((s,t,b+mu[s]+A,b+mu[t],A))
        L=np.zeros((n,n))
        for s,t,p,q,_ in E: L[s,s]-=np.exp(p);L[t,s]+=np.exp(p);L[t,t]-=np.exp(q);L[s,t]+=np.exp(q)
        try: a=np.r_[1,np.linalg.solve(-L[1:,1:],L[1:,0])]
        except np.linalg.LinAlgError: continue
        if not np.all(a>0) or not np.isfinite(a).all() or np.linalg.cond(L[1:,1:])>1e10: continue
        lw=np.full((n,n),-np.inf); 
        for s,t,p,q,_ in E: lw[s,t]=max(lw[s,t],p-q); lw[t,s]=max(lw[t,s],q-p)
        la=np.log(a); f=lw+la[:,None]-la[None,:]
        F=0;Fx=0
        for i in range(n):
            for l in range(n):
                if i==l: continue
                po=max(sum(f[p[k],p[k+1]] for k in range(len(p)-1)) for p in simple_paths(n,i,l))     # open path, closed by bath edges
                wo=max(sum(lw[p[k],p[k+1]] for k in range(len(p)-1)) for p in simple_paths(n,i,l))
                wb=max(sum(lw[p[k],p[k+1]] for k in range(len(p)-1)) for p in simple_paths(n,l,i))
                F=max(F,po);Fx=max(Fx,wo+wb)
        if Fx>1e-9:
            worst=max(worst,F/Fx); bad+=F>Fx*(1+1e-6)+1e-6
        if single: worstA=max(worstA,F/E[-1][4])
    return worst,worstA,bad
rng=np.random.default_rng(5); t0=time.time()
for N in (2,3,4):
    w,_,b=path_force_test(N,4000 if N<4 else 1500,rng,False); w1,a1,b1=path_force_test(N,4000 if N<4 else 1500,rng,True)
    print(f"N={N}: two driven edges max F/Fext {w:.4f} violations {b}; one fuelled edge max F/Fext {w1:.4f} violations {b1}, max F/affinity {a1:.4f}  t{time.time()-t0:.0f}",flush=True)

