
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
