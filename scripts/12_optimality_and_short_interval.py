
import numpy as np, sympy as sp
from scipy.optimize import brentq, minimize, fsolve
# ---- A: family, symbolic
r,M,K,dB,x,y=sp.symbols('r M K d_B x y',positive=True)
R=(y-r*x)+x**M*(r*y-x)
a=sp.simplify(sp.diff(R,x).subs({x:1,y:1})); b=sp.simplify(sp.diff(R,y).subs({x:1,y:1}))
A,B=sp.symbols('a b',positive=True); print('R_x,R_y:',sp.factor(a),b,' R(1,1)=',R.subs({x:1,y:1}))
for nm,gA,gB,dA,dB0 in [('A only',A/4,0,A/4,B),('both',3*A/10,B/5,A/5,4*B/5)]:
    det=lambda K_,d: sp.expand((A-gA-K_*dA)*(-B-gB-K_*d)+A*B)
    print(nm,sp.factor(det(K,dB0)),' d/d_dB at K=1:',sp.simplify(sp.diff(det(1,dB),dB)),' trace:',sp.simplify(A-gA-K*dA-B-gB-K*dB0))
# ---- A: nonlinear small-amplitude branch, own solver (cosine/Chebyshev-free finite differences)
def branch(M,rr,case,amp,n=200):
    a=(M-1)*rr-(M+1); b=rr+1
    gA,gB,dA,dB0=(a/4,0,a/4,b) if case=='A' else (.3*a,b/5,a/5,.8*b)
    h=np.pi/n; s=(np.arange(n)+.5)*h
    def lap(u): 
        e=np.concatenate([[u[0]],u,[u[-1]]]); return (e[2:]-2*e[1:-1]+e[:-2])/h**2
    def F(z):
        u,v,d=z[:n],z[n:2*n],z[-1]
        R=(v-rr*u)+u**M*(rr*v-u)
        return np.concatenate([dA*lap(u)+R+gA*(1-u),d*lap(v)-R+gB*(1-v),[u[0]-u[-1]-amp]])
    vA=1; vB=-(a-gA-dA)/b
    z0=np.concatenate([1+amp/2*vA*np.cos(s),1+amp/2*vB*np.cos(s),[dB0]])
    from scipy.optimize import root
    from scipy.sparse import csc_matrix
    # Newton with numerical Jacobian by complex step is overkill; dense analytic
    z=z0
    for it in range(30):
        f=F(z); 
        u,v=z[:n],z[n:2*n]; J=np.zeros((2*n+1,2*n+1))
        T=np.zeros((n,n)); i=np.arange(n); T[i,i]=-2; T[i[:-1],i[1:]]=1; T[i[1:],i[:-1]]=1; T[0,0]=T[-1,-1]=-1; T/=h*h
        Ru=-rr+M*u**(M-1)*(rr*v-u)-u**M; Rv=1+rr*u**M
        J[:n,:n]=dA*T+np.diag(Ru-gA); J[:n,n:2*n]=np.diag(Rv); J[n:2*n,:n]=-np.diag(Ru); J[n:2*n,n:2*n]=z[-1]*T-np.diag(Rv+gB); J[n:2*n,-1]=lap(v)
        J[-1,0]=1; J[-1,n-1]=-1
        dz=np.linalg.solve(J,-f); z=z+dz
        if np.abs(dz).max()<1e-12: break
    u=z[:n]; return np.abs(F(z)).max(), z[-1]/dB0, np.log(u.max()/u.min()), bool((np.diff(u)<0).all()), z[:2*n].min()
for M_ in (1.2,2,3.5):
    r0=(M_+1)/(M_-1)
    for c in 'AB':
        res=branch(M_,r0*1.01,c,0.02); L=res[2]
        Fmin=4*np.arctanh(np.tanh(L/4)/np.tanh(M_*L/4))
        print(M_,c,'F=%.5f F0=%.5f bound(L)=%.5f'%(2*np.log(r0*1.01),2*np.log(r0),Fmin),'res %.1e dB/dBcrit %.6f Lambda %.4f monotone %s min %.3f'%res)
# ---- B: osc W <= C D ; adversarial random inputs
def C(beta,L): return L*L/8 if beta==0 else (1-1/np.cosh(L*np.sqrt(beta)/2))/beta
rng=np.random.default_rng(1); n=400; worst=0
for t in range(4000):
    L=np.exp(rng.uniform(-1,2.5)); beta=0 if t%4==0 else np.exp(rng.uniform(-5,3)); h=L/n
    if t%2: u=np.sign(np.sin(rng.uniform(.3,8)*np.arange(n)/n*np.pi+rng.uniform(0,6)))
    else: u=np.cumsum(rng.normal(size=n))
    u=u-u.min(); 
    if u.max()==0: continue
    u/=u.max()
    if beta==0:
        g=-np.cumsum(u-u.mean())*h; W=np.concatenate([[0],np.cumsum(g)[:-1]*h])
    else:
        from scipy.linalg import solve_banded
        ab=np.zeros((3,n)); ab[1]=beta+2/h**2; ab[1,0]=ab[1,-1]=beta+1/h**2; ab[0,1:]=ab[2,:-1]=-1/h**2; W=solve_banded((1,1),ab,u)
    worst=max(worst,(W.max()-W.min())/C(beta,L))
print('B: max osc/(C D) =',worst)
# ---- width form of Theorem 5 against the paper's -2,+2 front (Lambda=1, F=1.336)
print('width-4 bound at Lambda=1:',4*np.arctanh(np.tanh(.25)/np.tanh(1.)),' with n=2:',4*np.arctanh(np.tanh(.25)/np.tanh(.5)))
# ---- random test of both width lemmas
bad1=bad2=0; g1=g2=9
for t in range(200000):
    k=rng.integers(2,6); m=rng.uniform(-3,3,k); cat=rng.random(k)<.6; m[~cat]=0
    lz=rng.normal(0,2,k); 
    if not cat.any(): continue
    Fc=max(abs(lz[i]-lz[j]) for i in range(k) if cat[i] for j in range(k) if j!=i)
    Lam=np.exp(rng.uniform(-3,1.5)); w=rng.exponential(size=k)**2; w/=w.sum()
    c=np.exp(m*Lam); z=np.exp(lz); Q=(w*c*z).sum()/((w*c).sum()*(w*z).sum())
    wd=max(m.max(),0 if (~cat).any() else -9)-min(m.min(),0 if (~cat).any() else 9)
    if Q>1:
        gap=np.tanh(wd*Lam/4)*np.tanh(Fc/4)-np.tanh(np.log(Q)/4); g2=min(g2,gap)
    P=w*z/(w*z).sum(); S=abs((m*(P-w)).sum()); g1=min(g1,wd*np.tanh(Fc/4)-S)
print('smallest slack: Thm2 width',g1,' Thm5 width',g2)
f=lambda m0,n,F: brentq(lambda L:np.tanh(m0*L/4)-np.tanh(n*L/4)*np.tanh(F/4),1e-3,F/m0*1.01)
L=f(2,4,3.); print('m0=2,n=4,F=3: tanh(L/2)=',np.tanh(L/2),' earlier',np.tanh(.75))

