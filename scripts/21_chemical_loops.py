"""Bound on the onset in terms of loops of reactions only (Theorem 1, Eq. (8) of the Letter).
(1) Responses in random networks: pairwise differences without diffusion, and values with diffusion.
(2) Random catalyzed networks with a zero growth rate at a nonzero wavenumber.
(3) Networks in which a single reaction is driven: random cases, and the smallest affinity found by minimization.
(4) A network whose path force is almost twice the only affinity.
Node 0 is the reservoir. All activities are 1 in the uniform state unless stated otherwise."""
import itertools, sys, time, numpy as np
from scipy.optimize import differential_evolution
t0=time.time()

def loop_affinity(E,A,e0):
    """largest |sum of affinities| over simple cycles of reactions through e0; 0 if there is none"""
    adj={}
    for e,(s,t) in enumerate(E): adj.setdefault(s,[]).append((t,A[e],e)); adj.setdefault(t,[]).append((s,-A[e],e))
    s,t=E[e0]; best=0.
    stack=[(t,{s,t},A[e0])]
    while stack:
        v,seen,acc=stack.pop()
        for w,a,e in adj[v]:
            if e==e0: continue
            if w==s: best=max(best,abs(acc+a))
            elif w not in seen: stack.append((w,seen|{w},acc+a))
    return best

def random_state(n,E,rng,scale=1.5):
    """stationary one-way fluxes at unit activities: random cycle currents plus log-normal backward fluxes"""
    I=np.zeros((n,len(E)))
    for e,(s,t) in enumerate(E): I[s,e]-=1; I[t,e]+=1
    u,sv,vt=np.linalg.svd(I); ns=vt[np.sum(sv>1e-10):]
    net=ns.T@(rng.normal(size=len(ns))*np.exp(rng.normal(0,1,len(ns)))) if len(ns) else np.zeros(len(E))
    net[abs(net)<1e-13]=0; back=np.exp(rng.normal(-1,scale,len(E)))
    return I,back+np.maximum(net,0),back+np.maximum(-net,0)

# (1) -------------------------------------------------------------------------------------------------------------
rng=np.random.default_rng(1); worst=np.zeros(3); nr=0; multi=0; nores=0
for _ in range(20000):
    n=int(rng.integers(3,7)); two=rng.random()<.4                                  # node 0 and n-1 species, one or two components
    parts=[list(range(n))] if not two else [list(range(k)) if j==0 else list(range(k,n)) for k in [int(rng.integers(1,n))] for j in (0,1)]
    E=[]
    for c in parts:
        if len(c)<2: continue
        E+=[(c[i],c[rng.integers(i)]) for i in range(1,len(c))]
        for _ in range(int(rng.integers(1,5))): E.append(tuple(int(q) for q in rng.choice(c,2,replace=False)))
    if not E: continue
    multi+=two; I,jp,jm=random_state(n,E,rng); A=np.log(jp/jm); m=len(E)
    C=np.zeros((m,n)); C[range(m),[s for s,t in E]]+=jp; C[range(m),[t for s,t in E]]-=jm
    L=-I@C; e=int(rng.integers(m)); b=I[:,e]*(jp[e]-jm[e]); B=np.tanh(loop_affinity(E,A,e)/4)
    v=np.zeros(n)
    for c in parts:
        if len(c)>1: v[c[1:]]=np.linalg.solve(L[np.ix_(c[1:],c[1:])],b[c[1:]])         # first node of a component as reference
    osc=max(np.ptp(v[c]) for c in parts)
    d=np.exp(rng.uniform(-7,5,n-1)); r=np.linalg.solve(L[1:,1:]+np.diag(d),b[1:]); rho=np.diag(L)[1:]/(np.diag(L)[1:]+d)
    worst=np.maximum(worst,[osc-B,(abs(r)-rho*osc).max(),(abs(r)/max(B,1e-300)).max() if B>1e-9 else 0]); nr+=1
print('(1) networks %d, of these %d with two components; largest excess of the range of v over tanh(A_e/4): %.1e, of |r_i| over its bound: %.1e; largest |r_i|/tanh(A_e/4): %.4f  t%.0f'%(nr,multi,*worst,time.time()-t0),flush=True)

# (2) -------------------------------------------------------------------------------------------------------------
def network(N,rng):
    E=[(0,int(i)) for i in range(1,N+1) for _ in range(rng.integers(0,3))]+[(i,j) for i in range(1,N+1) for j in range(i+1,N+1) for _ in range(rng.integers(0,4))]
    return E
def catalysis(N,m,rng,k):
    M=np.zeros((m,N))
    for e in rng.choice(m,min(k,m),replace=False): M[e,rng.integers(N)]=rng.choice([1,2,3])
    return M
def jac(N,E,jp,jm,M):
    I=np.zeros((N+1,len(E))); C=np.zeros((len(E),N+1))
    for e,(s,t) in enumerate(E): I[s,e]-=1; I[t,e]+=1; C[e,s]+=jp[e]; C[e,t]-=jm[e]
    return I[1:]@(C[:,1:]+(jp-jm)[:,None]*M)
def neutral(J,D):
    ev=np.linalg.eigvals(J/D[:,None]); return ev[(abs(ev.imag)<1e-9)&(ev.real>1e-7)].real
def weighted(E,A,M):
    return sum(abs(M[e]).sum()*np.tanh(loop_affinity(E,A,e)/4) for e in range(len(E)) if abs(M[e]).sum()>0)
def state(n,E,rng,scale):
    """as random_state, but the net fluxes are the projection of a random vector on the stationary fluxes and do not depend on a choice of basis"""
    I=np.zeros((n,len(E)))
    for e,(s,t) in enumerate(E): I[s,e]-=1; I[t,e]+=1
    z=rng.normal(size=len(E))*np.exp(rng.normal(0,1,len(E))); net=z-np.linalg.pinv(I)@(I@z); net[abs(net)<1e-12*abs(z).max()]=0
    back=np.exp(rng.normal(-1,scale,len(E))); return I,back+np.maximum(net,0),back+np.maximum(-net,0)
def at_zero(I,J,phi):
    """stability at K=0 for perturbations that keep all conserved amounts: largest real part relative to the largest entry, and number of conserved amounts"""
    U,sv,_=np.linalg.svd(I[1:]); k=int(np.sum(sv>1e-10)); Q=U[:,:k]; A=Q.T@(J/phi[None])@Q
    return np.linalg.eigvals(A).real.max()/max(1.,abs(A).max()),len(phi)-k
rows=[]
checked=0; gap=np.inf; wgap=np.inf
for N in (2,3,4):                                        # every network gets its diffusivities and concentrations before any selection; no network is skipped
    rng=np.random.default_rng([2,N]); tried=found=viol=0; low=lows=9.; cl={'stable':0,'stable, conserved amount':0,'marginal':0,'unstable':0}; res=0.
    for _ in range(250000):
        E=network(N,rng)
        if len(E)<2: continue
        I,jp,jm=state(N+1,E,rng,2.); M=catalysis(N,len(E),rng,int(rng.integers(1,4))); D=np.exp(rng.uniform(-6,6,N)); phi=np.exp(rng.normal(0,1,N)); tried+=1
        J=jac(N,E,jp,jm,M); K=neutral(J,D)
        if not K.size: continue
        z=weighted(E,np.log(jp/jm),M); found+=1; viol+=z<=1; low=min(low,z); a,c=at_zero(I,J,phi)
        # Quantitative test of Eq. (7). D is the coefficient of K, i.e. D_i phi_i.
        inflow=(np.maximum(I,0)@jp+np.maximum(-I,0)@jm)[1:]
        active=(abs(M).sum(0)>0)&(inflow>0)
        assert active.any()
        chi=max(K)*min(D[active]/inflow[active])
        ws=sum(np.tanh(loop_affinity(E,np.log(jp/jm),e)/4)*
               (abs(M[e])@(inflow/(inflow+max(K)*D))) for e in np.flatnonzero(abs(M).sum(1)))
        checked+=1; gap=min(gap,z-1-chi); wgap=min(wgap,ws-1)
        kind='unstable' if a>1e-9 else 'marginal' if a>-1e-9 else 'stable, conserved amount' if c else 'stable'; cl[kind]+=1
        if kind.startswith('stable'):
            lows=min(lows,z)
            for q in K: B=J-q*np.diag(D); res=max(res,np.linalg.svd(B,compute_uv=False)[-1]/abs(B).max())
    rows.append([tried,found]+list(cl.values()))
    print('(2) species %d: networks %d, with a zero growth rate at K>0: %d, violations %d, smallest sum of M_e tanh(F_e/4): %.4f; uniform state at K=0: %s; smallest sum if stable: %.4f; largest residual if stable: %.1e  t%.0f'%(N,tried,found,viol,low,cl,lows,res,time.time()-t0),flush=True)
print('(2) total: networks %d, with a zero growth rate %d, stable %d, stable with a conserved amount %d, marginal %d, unstable %d'%tuple(np.sum(rows,0)),flush=True)

print("finite-K checks:",checked,"min slack Eq. (7):",gap,"min weighted slack:",wgap,flush=True)
assert checked and min(gap,wgap)>-1e-8

# (3) -------------------------------------------------------------------------------------------------------------
def driven(N,E,f0,logk,delta):
    """detailed balance with unit equilibrium activities for all reactions except f0; returns the one-way fluxes in the stationary state"""
    p=np.exp(logk); q=p.copy(); p[f0]*=np.exp(delta); L=np.zeros((N+1,N+1))
    for e,(s,t) in enumerate(E): L[s,s]+=p[e]; L[t,s]-=p[e]; L[t,t]+=q[e]; L[s,t]-=q[e]
    a=np.ones(N+1); a[1:]=np.linalg.solve(L[1:,1:],-L[1:,0])
    return p*a[[s for s,t in E]],q*a[[t for s,t in E]]
rng=np.random.default_rng(3); res=[]; n1=0
for _ in range(400000):
    N=int(rng.integers(2,5)); pairs=[(i,j) for i in range(N+1) for j in range(i+1,N+1)]
    f=pairs[rng.integers(len(pairs))]; E=[p for p in pairs if rng.random()<.8]+[f,f] ; f0=len(E)-1
    if any(all(0 not in p or i not in p for p in E) and all(i not in p for p in E) for i in range(1,N+1)): continue
    M=np.zeros((len(E),N)); tot=2
    for _ in range(tot): M[f0 if rng.random()<.8 else rng.integers(len(E)),rng.integers(N)]+=1
    dl=rng.uniform(1.5,8)*rng.choice([-1,1])
    try: jp,jm=driven(N,E,f0,rng.uniform(-6,6,len(E)),dl)
    except np.linalg.LinAlgError: continue
    if not (np.isfinite(jp).all() and (jp>0).all() and (jm>0).all()): continue
    n1+=1; J=jac(N,E,jp,jm,M)
    if neutral(J,np.exp(rng.uniform(-6,6,N))).size:
        res.append((N,abs(dl)))
r=np.array(res); print('(3) one driven reaction, M=2: networks %d, with a zero growth rate at K>0: %d; smallest |affinity| for 2, 3, 4 species:'%(n1,len(r)),[('%.3f'%r[r[:,0]==N,1].min() if (r[:,0]==N).any() else '-') for N in (2,3,4)],'bound %.4f  t%.0f'%(2*np.log(3),time.time()-t0),flush=True)
def minimum(N,f,orders,cat,seed,it=1200):
    """smallest affinity of the one driven reaction (between the nodes f) at which a stable uniform state has a zero growth rate at K>0.
       orders: catalytic orders; cat: 'driven' if the driven reaction is the catalyzed one, else the pair of nodes of a separate catalyzed reaction"""
    pairs=[(i,j) for i in range(N+1) for j in range(i+1,N+1)]; E=pairs+[f]+([] if cat=='driven' else [cat]); ne=len(E); f0=len(pairs); c=ne-1
    S=np.array([s for s,t in E]); T=np.array([t for s,t in E]); I=np.zeros((N+1,ne)); I[S,range(ne)]-=1; I[T,range(ne)]+=1; mk=np.array(orders,float); Mt=mk.sum()
    def ev(X):
        n=len(X); p=np.exp(X[:,1:1+ne]); q=p.copy(); p[:,f0]*=np.exp(X[:,0]); C=np.zeros((n,ne,N+1)); C[:,range(ne),S]+=p; C[:,range(ne),T]-=q
        L=-I@C; a=np.ones((n,N+1)); a[:,1:]=np.linalg.solve(L[:,1:,1:],-L[:,1:,:1])[:,:,0]; J0=-(L*a[:,None,:])[:,1:,1:]
        j=(p[:,c]*a[:,S[c]]-q[:,c]*a[:,T[c]])[:,None]*I[1:,c]; J=J0+j[:,:,None]*mk
        D=np.exp(X[:,1+ne:1+ne+N]); lam=np.linalg.solve(D[:,:,None]*np.eye(N)-J0,j[:,:,None])[:,:,0]@mk          # the feedback condition is lam=1
        ph=np.exp(X[:,1+ne+N:]); s=np.linalg.eigvals(J/ph[:,:,None]).real.max(1)/abs(J/ph[:,:,None]).max((1,2)); return lam,s
    def obj(x):
        X=x.T if x.ndim==2 else x[None]; lam,s=ev(X); v=np.maximum(0,1.00001-lam)+np.maximum(0,s+1e-9); v=np.where(np.isfinite(v),v,1e3); o=np.where(v>0,50+50*np.minimum(v,1e3),X[:,0]); return o if x.ndim==2 else o[0]
    nd=1+ne+2*N; r=differential_evolution(obj,[(0,12)]+[(-16,16)]*(nd-1),popsize=12,maxiter=it,seed=seed,vectorized=True,updating='deferred',tol=1e-13,mutation=(.3,.9),recombination=.85,polish=False)
    lam,s=ev(r.x[None]); return (r.fun if r.fun<50 else np.nan),lam[0],s[0],Mt
cases=[(2,(2,1),(2,0),'driven'),(3,(2,1),(2,0,0),'driven'),(3,(2,1),(1,0,1),'driven'),(3,(2,1),(0,0,2),'driven'),(3,(2,1),(3,0,0),'driven'),(3,(0,1),(2,0,0),'driven'),
       (3,(2,1),(2,0,0),(3,1)),(3,(0,2),(2,0,0),(2,1)),(4,(2,1),(2,0,0,0),'driven'),(4,(2,1),(1,0,1,0),'driven'),(4,(2,1),(0,0,1,1),'driven')]
for cs in cases:
    b=[minimum(*cs,seed=s) for s in (1,2,3)]; b=min(b,key=lambda q:np.inf if np.isnan(q[0]) else q[0]); Mt=b[3]
    print('(3) species %d, driven %s, orders %s, catalyzed %s: smallest affinity %.4f, bound %.4f, feedback %.6f, stability %.1e  t%.0f'%(cs[0],cs[1],cs[2],cs[3],b[0],2*np.log((Mt+1)/(Mt-1)),b[1],b[2],time.time()-t0),flush=True)

# (4) -------------------------------------------------------------------------------------------------------------
E=[(0,1),(1,2),(2,3),(0,2),(1,3)]
for t in (1e-1,1e-3,1e-6):
    p=np.array([1,3,1,t,t],float); q=np.array([1,1,1,t,t],float); L=np.zeros((4,4))
    for e,(s,u) in enumerate(E): L[s,s]+=p[e]; L[u,s]-=p[e]; L[u,u]+=q[e]; L[s,u]-=q[e]
    a=np.ones(4); a[1:]=np.linalg.solve(L[1:,1:],-L[1:,0]); jp=p*a[[s for s,u in E]]; jm=q*a[[u for s,u in E]]; A=np.log(jp/jm)
    F=loop_affinity(E+[(0,1),(0,2),(0,3)],np.r_[A,0,0,0],1)
    print('(4) weak exchange %.0e: affinity of the driven reaction %.4f, largest loop affinity %.4f, path force %.4f, ratio %.5f'%(t,np.log(3),loop_affinity(E,A,1),F,F/np.log(3)))
