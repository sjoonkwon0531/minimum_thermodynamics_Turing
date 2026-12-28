"""Global cost enclosures in (B12). Decimal answers are outward-rounded.
A numerical root supplies rational trial points. The proof uses only rational
values, first derivatives, and the supporting plane of the convex objective.
"""
import csv, sys
from pathlib import Path
from fractions import Fraction as Q
import mpmath as mp
import sympy as S
X,H,R = S.symbols("X H R")
Z=1-2*X-H
L=(1-R)*(Z-X**2)-Z*R*(1-H/2)
N=L+(1-R)**2*((1-H)*Z+X**2)
M=2-(4-H)*R
U=M*N
V=R*(H-2*R)*L
vars_=(X,H,R)
terms=[U,V,U.diff(H),U.diff(R),V.diff(H),V.diff(R)]
eval_q=S.lambdify(vars_,[S.expand(4*f) for f in terms],"math")
eval_mp=S.lambdify(vars_,terms,"mpmath")

def grad(x,h,r):
    a,b,c,d,e,f=eval_mp(x,h,r)
    return c/a-e/b,d/a-f/b

def trial(x):
    mp.mp.dps=85
    t=mp.mpf(x.numerator)/x.denominator
    eps=1-2*t-t*t
    j=1/(3*(3-2*t))
    h,r=mp.findroot(lambda a,b:grad(t,a,b),((mp.mpf(1)/3+2*j)*eps,j*eps),tol=mp.mpf('1e-66'))
    return Q(mp.nstr(h,48)),Q(mp.nstr(r,48))

def log_interval(u):
    # 2*atanh(v) via rational partial sums, 1 <= mantissa < 2.
    k=u.numerator.bit_length()-u.denominator.bit_length()
    if 2**k>u:k-=1
    assert k>=0
    def series(b):
        assert 1<=b<=2
        v=(b-1)/(b+1)
        n=26
        a=2*sum(v**(2*i+1)/(2*i+1) for i in range(n))
        return a, a+2*v**(2*n+1)/((2*n+1)*(1-v*v))
    a,b=series(Q(2))
    c,d=series(u/2**k)
    return k*a+c,k*b+d

def fmt(q,n,up=False):
    k=10**n
    i= -((-q*k)//1) if up else (q*k)//1
    return f'{i//k}.{i%k:0{n}d}'

def one(s):
    x=Q(s)
    assert Q(41,100)<=x and (1+x)**2<2
    h,r=trial(x)
    z=1-2*x-h
    g=1-h+x*x/z
    A=2*(1-r)/(2-h)
    B=(2-3*r)/(A*g)
    assert 1<A and 1<B and 0<2*r<h<1-2*x-x*x and x*x<z
    a,b,c,d,e,f=eval_q(x,h,r)
    assert all(isinstance(k,Q) for k in (a,b,c,d,e,f))
    E=a/b
    assert E==(A-r)*(B-r)/((A-1)*(B-1)*r)
    # Independent unnormalized determinant coefficients for unit activities.
    J=2*(1-r)-A
    assert J==A*(1-h) and J-B<0
    assert (2-3*r)-J*B==A*B*x*x/z and J*B*x/z-A*x*B==2*A*B*x*x/z
    assert J>A*x and 1/z<6
    dh=c/a-e/b
    dr=d/a-f/b
    # Supporting plane on a box of side lengths 0.012 and 0.006.
    err=Q('0.012')*abs(dh)+Q('0.006')*abs(dr)
    lo,hi=log_interval(E)
    lo-=err
    assert hi-lo<Q(1,10**20)
    old2=(2+(1+x)**2)/(2-(1+x)**2)
    old=2*log_interval(old2)[1]
    assert old<lo
    C=E*(1-2*x-x*x)**3
    return [s,str(h),str(r),fmt(lo,13),fmt(hi,13,True),fmt(old,9,True),fmt(1/z,10),fmt(C,9),format(float(err),'.3g')]

def main(dest):
    xs=['0.41','0.411','0.412','0.413','0.414','0.4141','0.4142','0.41421','0.414213','0.4142135','0.41421356','0.4142135623']
    with (dest/'frontier.csv').open('w',newline='') as out:
        w=csv.writer(out)
        w.writerow(['chi','trial_h_rational','trial_r_rational','F_lower','F_upper','B3_inversion_upper_round','trial_Y_over_X_floor','trial_E_eps3_floor','plane_error_approx'])
        for s in xs:
            row=one(s)
            print(row[0],*row[3:])
            w.writerow(row)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    main(Path(sys.argv[1]))
