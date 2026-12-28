import numpy as np
from scipy.optimize import differential_evolution
# (a) published condition Eqs. 30,31,33 (R1=R2=1 and random), d=1e6
def W(z,d,stab=False):
    lb12,lk12,lb21,lr=z[:4]  # choose v2/v1=r, k21 from (30), k21>0; scale v1=1
    v2=np.exp(lr);b12,k12,b21=np.exp(lb12),np.exp(lk12),np.exp(lb21)
    k21=(b12*v2**2+k12-b21*v2**3)/v2
    if k21<=0:return 1e3
    J22=2*b12*v2-3*b21*v2**2-k21;J11=-(b12*v2**2+k12);C=J22+J11/d
    if C<=0:return 100+min(50,-C/k21)
    if stab and J22+J11>=0:return 90
    return np.log(b12*k21/(b21*k12))
for d in (1e6,100,2):
    for st in (False,True):
        r=min((differential_evolution(W,[(-12,12)]*4,args=(d,st),seed=s,maxiter=3000,tol=1e-13,popsize=20) for s in (0,1)),key=lambda r:r.fun);print('Eq.33 d',d,'K=0 stable required',st,'min W %.5f'%r.fun)
# (b) full three-species model, exact steady state, D1=D3=d D2, second cycle at equilibrium, Gamma'=1
def full(z,d,eqm=True):
    p=np.exp(z);v=np.r_[p[0],1.,p[1]];b12,b21,k12,k21=p[2:6]
    # X3 edges: rates at steady state must balance: J(1->2)=J12 ; with second cycle eq.: k13k32k21/(k12k23k31)=1
    k13,k23=p[6],p[7]
    J=b12*v[0]-b21+k12*v[0]-k21   # net 1->2 (v2=1)
    # steady: net 2->3 = J, net 3->1 = J :  k23*1-k32 v3=J ; k31 v3-k13 v1=J
    k32=(k23-J)/v[2];k31=(J+k13*v[0])/v[2]
    if k32<=0 or k31<=0:return None
    g=np.log(k13*k32*k21/(k12*k23*k31))
    A=np.array([[-(b12+k12)-k13,-2*b12*v[0]+3*b21+k21,k31],[b12+k12,2*b12*v[0]-3*b21-k21-k23,k32],[k13,k23,-k31-k32]])
    return A,g,np.log(b12*k21/(b21*k12))
def obj(z,d):
    q=full(z,d)
    if q is None:return 1e3
    A,g,w=q;s0=np.sort(np.linalg.eigvals(A).real)[1]  # one zero from conservation
    sc=abs(A).max()
    D=np.array([d,1,d]);best=-9
    ks=np.exp(np.linspace(-25,8,60))*sc
    e=np.linalg.eigvals(A[None]-ks[:,None,None]*np.diag(D)).real.max(1)
    pen=50*abs(g)
    if s0>=0:return 60+pen
    if e.max()<=0:return 60+pen+min(20,-e.max()/sc)
    return abs(w)+pen
for d in (1e6,):
    for s in (0,1):
        r=differential_evolution(obj,[(-9,9)]*8,args=(d,),seed=s,maxiter=1500,popsize=12,tol=1e-12);q=full(r.x,d);print('full 3-species model',d,'obj %.4f'%r.fun,'gamma2',q[1],'W',q[2],np.round(r.x,2),flush=True)
