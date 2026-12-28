import os; os.environ['OPENBLAS_NUM_THREADS']='1'
# independent minimiser: unknown log one-way rate constants of the frozen (linear) network, KD, phi. 
import numpy as np, sys, time
from itertools import combinations
def cycles(N,E,e0):
    # simple cycles through e0 as list of (edge,sign); diffusion edges = zero force => between any species and 0
    s,t=E[e0];out=[]
    def rec(v,seen,p):
        if v==s: out.append(p);return
        for w in range(N+1):
            if w in seen and w!=s: continue
            if w==v: continue
            for e,(a,b) in enumerate(E):
                if e==e0: continue
                if (a,b)==(v,w): yield_(w,seen,p,(e,1))
                elif (b,a)==(v,w): yield_(w,seen,p,(e,-1))
            if v==0 or w==0: yield_(w,seen,p,None)
    def yield_(w,seen,p,x): rec(w,seen|{w},p+[x])
    rec(t,{t},[(e0,1)]);
    # drop trivial cycle that uses only e0 with a second pass through diffusion edges is allowed (0-force)
    return out
class P:
    def __init__(s,N,E,cat):
        s.N,s.E=N,E;ne=len(E);s.m=np.zeros((ne,N))
        for e,d in cat.items():
            for k,v in d.items(): s.m[e,k-1]=v
        rows=[]
        for e in cat:
            for c in cycles(N,E,e):
                r=np.zeros(ne)
                for x in c:
                    if x is not None:r[x[0]]+=x[1]
                rows.append(r)
        s.C=np.unique(np.array(rows),axis=0);s.S=np.zeros((N+1,ne));s.ne=ne;s.nd=2*ne+2*N;s.cat=list(cat)
        for e,(a,b) in enumerate(E): s.S[a,e]-=1;s.S[b,e]+=1
        s.a=np.array([a for a,b in E]);s.b=np.array([b for a,b in E]);s.M=np.abs(s.m).sum()
    def ev(s,X):
        n=len(X);N=s.N;kp=np.exp(X[:,:s.ne]);km=np.exp(X[:,s.ne:2*s.ne]);kd=np.exp(X[:,2*s.ne:2*s.ne+N]);ph=np.exp(X[:,2*s.ne+N:])
        W=np.zeros((n,s.ne,N+1));I=np.arange(s.ne);W[:,I,s.a]=kp;W[:,I,s.b]=-km
        A=np.einsum('ie,nek->nik',s.S,W)
        act=np.ones((n,N+1));act[:,1:]=np.linalg.solve(A[:,1:,1:],-A[:,1:,0:1])[...,0]
        jp=kp*act[:,s.a];jm=km*act[:,s.b];F=np.abs(np.log(jp/jm)@s.C.T).max(1)
        J0=A[:,1:,1:]*act[:,None,1:];J=J0+np.einsum('ie,ne,ek->nik',s.S[1:],jp-jm,s.m)
        K=np.zeros((n,N,N));K[:,range(N),range(N)]=kd
        # onset: max real eigenvalue lam of (KD-J0)^-1 (J-J0) >=1
        ew=np.linalg.eigvals(np.linalg.solve(K-J0,J-J0));lam=np.where(abs(ew.imag)<1e-9,ew.real,-9).max(1)
        B=J/ph[:,None,:];st=np.linalg.eigvals(B).real.max(1)/abs(B).max((1,2))
        return F,lam,st
    def cost(s,X,mg=1e-4):
        with np.errstate(all='ignore'):
            try:F,l,t=s.ev(X)
            except np.linalg.LinAlgError:return np.full(len(X),1e6)
        v=np.maximum(0,1+mg-l)+np.maximum(0,t+1e-7);c=np.where(v>0,100+100*np.minimum(v,1e3),F);return np.where(np.isfinite(c),c,1e6)
def opt(p,R,seed,tmax,start=True,mg=1e-4,rs=9,npop=None):
    rng=np.random.default_rng(seed);t0=time.time();n=npop or 8*p.nd;pool=[]
    if start:
        tot=0
        while tot<1e6 and time.time()-t0<tmax*.4 and sum(map(len,pool))<n:
            X=rng.uniform(-min(rs,R),min(rs,R),(20000,p.nd));c=p.cost(X,mg);pool.append(X[c<100]);tot+=20000
        Y=np.concatenate(pool);nf=len(Y)
        if nf==0:return None,tot,0
        while len(Y)<n:Y=np.r_[Y,Y+rng.normal(0,.1,Y.shape)]
        Y=Y[:n]
    else:Y=rng.uniform(-R,R,(n,p.nd));nf=tot=0
    c=p.cost(Y,mg);it=0
    while time.time()-t0<tmax:
        i=rng.permuted(np.tile(np.arange(n),(n,1)),axis=1)[:,:3] if it%50==0 else i[rng.permutation(n)]
        f=rng.uniform(.3,.9,(n,1));b=Y[c.argmin()] if rng.random()<.5 else Y[i[:,0]]
        V=(Y+f*(b-Y) if rng.random()<.5 else Y[i[:,0]])+f*(Y[i[:,1]]-Y[i[:,2]]);V=np.where(rng.random(V.shape)<.9,V,Y);V=np.clip(V,-R,R)
        d=p.cost(V,mg);k=d<=c;Y[k]=V[k];c[k]=d[k];it+=1
        if it%300==0 and c.max()-c.min()<1e-7:break
    return c.min(),tot,nf
def full(N,cats):
    E=[(a,b) for a,b in combinations(range(N+1),2)];n=len(E);return P(N,E+[(a,b) for a,b,_ in cats],{n+i:c[2] for i,c in enumerate(cats)})
if __name__=='__main__':
    T=dict(Brus=P(2,[(0,1),(1,0),(1,2),(2,1)],{3:{1:2}}),Schn=P(2,[(0,1),(1,0),(0,2),(2,1)],{3:{1:2}}),Gray=P(2,[(0,2),(2,0),(1,0),(2,1)],{3:{1:2}}))
    for k,p in T.items():
        for R in (8,13):
            print(k,'range',R,[ '%.5f'%opt(p,R,sd,14,start=False,mg=1e-5)[0] for sd in(1,2)],flush=True)
    N={'AB(C),BC(C)':(3,[(1,2,{3:1}),(2,3,{3:1})]),'AB(C2),BC(C)':(3,[(1,2,{3:2}),(2,3,{3:1})]),'N4 AB(C),BC(D)':(4,[(1,2,{3:1}),(2,3,{4:1})]),
       'AB(A),AC(B)':(3,[(1,2,{1:1}),(1,3,{2:1})]),'AB(A),AC(C)':(3,[(1,2,{1:1}),(1,3,{3:1})]),'N4 AB(D),BC(C)':(4,[(1,2,{4:1}),(2,3,{3:1})]),'N4 all D':(4,[(1,2,{4:1}),(2,3,{4:1}),(3,4,{4:1})])}
    for k,(n,c) in N.items():
        p=full(n,c);b=2*np.log((p.M+1)/(p.M-1));print(k,'M',p.M,'bound %.4f'%b,[opt(p,18,sd,35 if k!='N4 all D' else 70) for sd in(1,2)],flush=True)
