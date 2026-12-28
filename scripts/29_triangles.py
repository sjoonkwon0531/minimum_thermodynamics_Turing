"""Independent signed-order triangle stress test. No optimizer or prior screen."""
from pathlib import Path
from itertools import product
import sys,csv
import numpy as np
def main(out):
    n=30000
    rng=np.random.default_rng(120328)
    # Two edges on each of 0 -> A, A -> B, B -> 0. Unit activities.
    net=rng.uniform(-2,2,(n,1))
    share=rng.uniform(-5,5,(n,3))
    flux=np.stack([share,net-share],axis=2).reshape(n,6)
    base=np.exp(rng.uniform(-4,2,flux.shape))
    p=base+np.maximum(flux,0)
    q=base+np.maximum(-flux,0)
    z=np.log(p/q)
    assert np.all(abs(z[:,::2]-z[:,1::2])>1e-12)
    # All three parallel cycles and eight triangles.
    f=np.repeat(abs(z[:,::2]-z[:,1::2]),2,axis=1)
    for i in product([0,1],[2,3],[4,5]):
        f[:,i]=np.maximum(f[:,i],abs(z[:,i].sum(axis=1))[:,None])
    order=np.zeros((n,6,2))
    cols=rng.random((n,12)).argsort(axis=1)
    num=rng.integers(1,4,n)
    for k in range(3):
        order.reshape(n,12)[np.arange(n),cols[:,k]]=rng.choice([-3,-2,-1,1,2,3],n)*(num>k)
    # Reconstruct J, turnover and the flux derivative from the six channels.
    S=np.array([[1,1,-1,-1,0,0],[0,0,1,1,-1,-1]])
    assert abs(flux@S.T).max()<1e-13
    df=p[:,:,None]*(S.T<0)-q[:,:,None]*(S.T>0)
    L=-(S@df)
    lam=np.diagonal(L,axis1=1,axis2=2)
    J=S@(df+flux[:,:,None]*order)
    T=(abs(order)*np.tanh(f[:,:,None]/4)).sum(axis=1)
    assert np.max(np.diagonal(J,axis1=1,axis2=2)/lam+1-T)<1e-12
    # Unit K and mobilities. No homogeneity stability filter in the kernel test.
    B=J-np.eye(2)
    gamma=(T*lam/(lam+1)).sum(axis=1)
    test=gamma<1-1e-10
    assert np.all(np.linalg.det(B[test])>0)
    v=np.array([.6,.8])
    H=np.outer(v,v)
    singular=np.linalg.svd(B[test]@H,compute_uv=False)
    assert np.all(singular[:,0]>1e-10) and np.max(singular[:,1]/singular[:,0])<1e-12
    assert np.all(np.linalg.det(B[test]@np.diag([1,-1]))<0)
    # Nonzero residuals in the resolvent inequality.
    u=rng.standard_normal((n,2,1))
    eps=np.max(abs(np.linalg.solve(L+np.eye(2),B@u)),axis=(1,2))
    assert np.all(np.max(abs(u[test]),axis=(1,2))<=eps[test]*(1+T[test].sum(1)/(1-gamma[test]))+1e-10)
    print('draws',n,'Gamma below cutoff',test.sum(),'with singular and indefinite Hessians and residual tests')
    # Retune mobilities to put the first minimum at K=1, with ideal H.
    trace=np.trace(J,axis1=1,axis2=2)
    det=np.linalg.det(J)
    inds=np.flatnonzero((trace<-1e-9)&(det>1e-9)&(np.maximum(J[:,0,0],J[:,1,1])>1e-9))
    rows=[]
    from bulk import bound,capped
    tighter=[];joint=[];losses=[]
    for i in inds:
        a=0 if J[i,0,0]>0 else 1
        p0=J[i,a,a]; q0=trace[i]-p0
        d=np.zeros(2)
        d[a]=p0/(1+np.sqrt(1-p0*q0/det[i]))
        d[1-a]=det[i]/d[a]
        assert abs(p0/d[a]+q0/d[1-a]-2)<1e-8
        assert abs(np.linalg.det(J[i]-np.diag(d)))<1e-8*max(1,det[i])
        assert p0>d[a]
        active=(order[i]!=0).any(axis=0)
        x=min((d/lam[i])[active])
        gap=T[i].sum()-1-2*x
        rc=max(1.,(d[1-a]/lam[i,1-a])/(d[a]/lam[i,a]))
        tighter.append(T[i].sum()-max(bound(x),1+2*x+1/rc))
        joint.append(T[i].sum()-capped(x,rc)[2])
        if T[i].sum()<2+2*x:
            mass=np.abs(order[i]).sum()
            cap=f[i][np.abs(order[i]).sum(1)>0].max()
            delta=min(2*x,1/(mass*np.expm1(cap)))
            z0=p0/lam[i,a]-2*x
            assert 0<z0<1
            losses.append(T[i].sum()-1-2*x-z0-max(0,x*x-(1-delta)*z0)/max(z0,(x+z0)**2))
        assert gap>1e-10 and tighter[-1]>-1e-10
        rows.append([i,a,d[0],d[1],x,T[i].sum(),gap])
    assert rows
    assert min(joint)>-1e-10 and min(losses,default=1)>-1e-10
    print('B11 min slack',min(joint),'nontrivial B10 cases',len(losses),'min pointwise slack',min(losses,default=None))
    print('min R9 combined slack',min(tighter))
    print('double roots',len(rows),'minimum S-1-2chi',min(r[-1] for r in rows))
    with (out/'triangles.csv').open('w',newline='') as h:
        w=csv.writer(h);w.writerow(['draw','activator_index','mobility_A','mobility_B','chi','S','slack']);w.writerows(rows)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    main(Path(sys.argv[1]))
