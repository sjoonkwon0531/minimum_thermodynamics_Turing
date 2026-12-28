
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
