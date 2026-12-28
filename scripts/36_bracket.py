"""Rational lower bias and realizable upper cost beyond the convexity window."""
from fractions import Fraction as Q
import sys,csv,importlib
from pathlib import Path
cert=importlib.import_module('34_frontier')
def one(s):
    x=Q(s)
    lo,hi=Q(1,2),Q(1)
    def residual(t):
        d=min(2*x,(1-t)/2-(1-t*t)/(16*(1+2*x)))
        return (2*t-1-2*x)*(1-d)-x*x
    for _ in range(100):
        u=(lo+hi)/2
        if residual(u)<0:lo=u
        else:hi=u
    assert residual(lo)<0<=residual(hi)
    # Rationalize the lower endpoint downward before computing logs.
    lo=Q(int(lo*10**17),10**17)
    L=2*cert.log_interval((1+lo)/(1-lo))[0]
    old=2*cert.log_interval((2+(1+x)**2)/(2-(1+x)**2))[1]
    assert old<L
    from scipy.optimize import minimize
    X=float(x)
    def witness(point):
        H=point[0]*(1-2*X-X*X)
        Z=1-2*X-H
        R=point[1]*min(H/2,(Z-X*X)/(Z-X*X+Z*(1-H/2)))
        return H,R
    def goal(point):
        H,R=witness(point)
        a,b,*_=cert.eval_q(X,H,R)
        return a/b
    fit=minimize(goal,[.65,.45],method='Nelder-Mead',bounds=[(.00001,.99999)]*2,
                 options=dict(xatol=1e-11,fatol=1e-9,maxiter=500))
    h,r=[Q(round(v*10**10),10**10) for v in witness(fit.x)]
    z=1-2*x-h
    A=2*(1-r)/(2-h)
    B=(2-3*r)/(A*(1-h+x*x/z))
    assert A>1 and B>1 and 0<2*r<h<1-2*x-x*x
    assert z*(2-3*r)==A*B*(x+z)**2 and 2*(1-r)-A-B<0
    E=(A-r)*(B-r)/(r*(A-1)*(B-1))
    alt=(1+2*x)**2
    Ea=((2+alt)/(2-alt))**2 if alt<2 else E+1
    U=cert.log_interval(min(E,Ea))[1]
    assert L<U
    return [s,cert.fmt(old,8,True),cert.fmt(L,8),cert.fmt(U,8,True),
            'A3' if Ea<E else 'triangle',str(h),str(r),cert.fmt(1/z,6)]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    with (Path(sys.argv[1])/'brackets.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('chi B3_upper_round B10a_lower feasible_upper chosen triangle_h triangle_r triangle_Y_over_X_floor'.split())
        for s in ['0.01','0.05','0.10','0.15','0.2','0.25','0.3','0.35','0.38','0.40','0.405','0.409']:
            a=one(s)
            print(*a[:5]);w.writerow(a)
