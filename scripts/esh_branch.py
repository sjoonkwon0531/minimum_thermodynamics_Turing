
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
