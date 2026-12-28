"""Construct exact rational finite-diffusion witnesses and test the sharp limits."""
from fractions import Fraction as Q
from math import log,sqrt,tanh,pi
from pathlib import Path
import sys,csv
import numpy as np
from bulk import opt,bound,ceiling
def output(name,rows):
    with (dest/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
def construct(x,z):
    # Per-link forward fraction 1-e, backward e, circulation B->A->0->B.
    e=(1-2*x-z)/4
    assert 0<e<Q(1,4)
    m=((x+z)**2/(z*(1-e))+e)/(1-2*e)
    assert 0<m<=2
    # Construct from the six gross rates, including feedback on A->0.
    p=(m+(2-m))*(1-2*e)-1
    n=m*(1-2*e)-e
    b=1-e; y=x/z
    assert (p-1)<0 and n>0 and p==2*x+z
    assert b*n-p==x*y and x-p*y==-2*x*y
    assert x-p<0
    F=3*log(float((1-e)/e))
    S=1+2*x+max(x*x,z)
    assert S<2 and (2-S)**2*(1-e)**3>(2+S)**2*e**3
    return e,m,p,n,b,y,F
def approach():
    rows=[]
    for R in map(Q,['1.1','1.5','2','3','4','5','5.8','6','10','27','100']):
        # round UP from max(1/R,3-2sqrt(2)) then take an interior sequence
        for j in [4,8,16,24,32,40]:
            scale=2**j
            z0=max(float(1/R),3-2*sqrt(2))
            z=Q(int(scale*z0)+1,scale)
            e=Q(1,scale**2)
            x=(1-4*e-z)/2
            assert 1/z<=R and x>0
            ee,m,p,n,b,y,F=construct(x,z)
            assert ee==e
            gap=ceiling(float(R))-float(x)
            assert 0<gap<1/scale
            rows.append(dict(cap=R,index=j,z=z,chi=x,e=e,order=m,F=F,gap=gap))
    output('cap_sequence.csv',rows)
    print('M=2 cap sequences',len(rows),'max final gap',max(r['gap'] for r in rows if r['index']==40))
def transport():
    data=[]
    # Science 336, 721 (2012), DOI 10.1126/science.1221920, effective D, um^2/s.
    for a,A in [('Squint','3.2'),('Cyclops','0.7')]:
        for b,B in [('Lefty1','11.1'),('Lefty2','18.9')]:
            DA=Q(A);DB=Q(B);R=DB/DA;z=1/R;x=Q(1,10)
            e,m,p,n,s,y,F=construct(x,z)
            # K=1 at the specified reference wavelength, unit concentrations.
            rate=float(DA)*(2*pi/100)**2/float(x)
            J=np.array([[float(p),float(s)],[-float(n),-1]])
            det=lambda t:np.linalg.det(J-np.diag([float(x),t*float(y)]))
            assert det(.99)>0>det(1.01)
            # Verify stable side globally by minimizing a quadratic on K>=0
            def check(t):
                b=float(x)-float(p)*float(y)*t
                d=float(x*y)*t
                return np.linalg.det(J)-min(0,b)**2/(4*d)
            assert check(.99)>0>check(1.01)
            def growth(t):
                return max(np.linalg.eigvals(J-np.diag([float(x),t*float(y)])).real)*rate
            assert growth(.99)<0<growth(1.01)
            data.append(dict(A=a,B=b,DA=A,DB=B,R=float(R),ceiling=ceiling(float(R)),chi=x,e=e,
                order_AB=m,order_A0=m-2,F=F,turnover_per_s=rate,minus=growth(.99),plus=growth(1.01)))
    output('transport.csv',data)
    for r in data:print(r['A'],r['B'],*(round(float(r[t]),8) for t in ['R','ceiling','F','turnover_per_s','minus','plus']))
    # Exact continuum interval 2 <= R <= 60 at chi=0.1.
    import sympy as sp
    Z=sp.Symbol('Z')
    E=(sp.Rational(4,5)-Z)/4
    W=sp.factor(Z*(1-E)*(2-5*E)-(sp.Rational(1,10)+Z)**2)
    assert sp.diff(W,Z).expand().as_poly().all_coeffs() and all(c>0 for c in sp.Poly(sp.diff(W,Z),Z).all_coeffs())
    assert W.subs(Z,sp.Rational(1,60))>0
    print('allocation slack',W)
def all_orders():
    rows=[]
    for x in [.01,.1,.25,.4,.6,.62,.8,1.,1.5,2.,2.4,2.42,3.,8.]:
        z=opt(x)
        for j in [6,9,12]:
            e=10.**(-j)
            if z>0:
                p=2*x+z
                q=z*(1-e)*(1+p-e)/(x+z)**2
                assert z<q<1
                y=x*q/z
                M=(1+p+1-q)/(1-2*e)
                F=3*log((1-e)/e)
                C=np.array([[p,1-e],[-(1+p-e),-q]])
                D=np.diag([x,y])
                H=np.diag([q/(2*p),1.])
            else:
                # Both species have their own exchange pairs. Choose l to make the trace negative.
                u=e; l=8*x/u;F=2*log(9)
                M=(2+2*x+2*u)/tanh(F/4)
                # Work in coordinates similar via diag(1,l), with rescaled Hessian.
                C=np.array([[x+u,u/l],[-u*l,x-u]])
                D=x*np.eye(2); H=np.array([[1,.5],[.5,1]])
            S=M*tanh(F/4)
            assert S>=bound(x)-1e-12
            assert np.trace(C@H)<0
            for K in [0,.1,.9,1.,1.1,4.]:
                assert abs(np.linalg.det(C-K*D)-np.linalg.det(D)*(K-1)**2)<1e-9
            rows.append(dict(chi=x,index=j,S=S,infimum=bound(x),gap=S-bound(x)))
    output('weighted_sequence.csv',rows)
    print('all-order witnesses',len(rows),'max final gap',max(r['gap'] for r in rows if r['index']==12))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    dest=Path(sys.argv[1]);dest.mkdir(exist_ok=True)
    approach();transport();all_orders()
