"""Exact rational bounds for the general finite-order cost.
The grid only selects a rational witness. A lower bound is never based on the grid.
Run with OUT or OUT x M R. Columns report outward-rounded log costs.
"""
from fractions import Fraction as Q
from pathlib import Path
from importlib import import_module
import sys,csv
logI=import_module('34_frontier').log_interval
fmt=import_module('34_frontier').fmt
def witness(x,M,R,z):
    if not 0<z<1:return None
    P=1+2*x+z;g=(x+z)**2/z
    q0=P+1-M
    e=min((min(1,R*z)-q0)/(2*M),(P-q0*g)/(2*M*g+P+1))
    if e<=0:return None
    q=q0+2*M*e
    assert 0<e<Q(1,2) and z<q<=min(1,R*z)
    n=q*g/(1-e); w=1-2*e
    m=(n+e)/w; a=(P-n-e)/w; b=(1-q)/w
    assert min(m,a,b)>=0 and m+a+b==M
    assert z*(1-e)*n==q*(x+z)**2 and w*(m+a)==P and w*b==1-q
    return ((1-e)/e)**3,z,e,q
def lower(x,M,R):
    # S=1+2x+max(z,1-(R-1)z,f(z)). Rational interval enclosure
    # for f on [0,min(x^2,1)] and z beyond it. Combine with the cap.
    if x*x>=1+2*x or R==1:return 2+2*x
    hi=min(x*x,Q(1));lo=Q(0)
    # Bisection on the monotone part of the scalar envelope.
    for _ in range(72):
        z=(lo+hi)/2
        deriv=(x+z)**3+z-x-2*x*x
        if deriv<0 or (R*z<1 and R*(x+z)**2<1+2*x+z):lo=z
        else:hi=z
    # z_c is above x^2 if and only if the cap dominates there.
    if R*x*x<1:return 1+2*x+1/R
    # Lower bounds over the isolating interval use positive denominators.
    return 1+2*x+max(lo,1-(R-1)*hi,lo+max(0,x*x-hi)/(x+hi)**2)
def weaker(x,M,R):
    B=lower(x,M,R)
    if B>=M:return None
    return ((M+B)/(M-B))**2
def one(x,M,R):
    assert x>0 and M>0 and R>=1
    a=weaker(x,M,R)
    if a is None:return [x,M,R,'infeasible','','','','','']
    if M>2+2*x:
        b=((M+2+2*x)/(M-2-2*x))**2
        return [x,M,R,'exchange infimum bound',fmt(logI(a)[0],9),fmt(logI(b)[1],9,True),'','','']
    # Dyadic rational approximation to the shape minimizing the envelope.
    l=Q(0);h=Q(1)
    for _ in range(80):
        z=(l+h)/2
        if (z<x*x and (x+z)**3+z<x+2*x*x) or (R*z<1 and R*(x+z)**2<1+2*x+z):l=z
        else:h=z
    grid=[l,h,1/R,x*x]+[Q(i,500) for i in range(1,500)]
    cases=[u for z in grid if (u:=witness(x,M,R,z))]
    if not cases:return [x,M,R,'unresolved',fmt(logI(a)[0],9),'','','','']
    b,z,e,q=min(cases)
    assert b>=a
    return [x,M,R,'triangle',fmt(logI(a)[0],9),fmt(logI(b)[1],9,True),z,e,q]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    if len(sys.argv)==5:print(one(*map(Q,sys.argv[2:])));sys.exit()
    with (Path(sys.argv[1])/'general.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow('x M R status F_lower F_upper z reverse q'.split())
        for params in ['.1 2 2','.2 2 10','.3 2 10','.41 2 6','.48 2.4 3','.5 2.5 10','.6 2.6 4','.7 3.1 1.5','.7 3 2.5','1 3.95 1.1','1 3.9 10','1.4 4.7 100','2 5.99 1.5','2.3 6.6 15','3 10 1','1 3 100','.1 1.2 40']:
            row=one(*map(Q,params.split()));print(params,*row[3:6]);w.writerow(row)
