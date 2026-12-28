"""Exact limiting slope from the positive root. Rational interval arithmetic."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('enable assertions')
class I:
    def __init__(s,a,b=None):
        s.l=Q(a);s.u=Q(a if b is None else b)
        assert s.l<=s.u
    def __add__(s,x):
        x=box(x);return I(s.l+x.l,s.u+x.u)
    __radd__=__add__
    def __neg__(s):return I(-s.u,-s.l)
    def __sub__(s,x):return s+-box(x)
    def __rsub__(s,x):return box(x)+-s
    def __mul__(s,x):
        x=box(x);t=[a*b for a in (s.l,s.u) for b in (x.l,x.u)]
        return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(s,x):
        x=box(x);assert x.l*x.u>0
        return s*I(1/x.u,1/x.l)
    def __rtruediv__(s,x):return box(x)/s
def box(x):return x if isinstance(x,I) else I(x)
def poly(t,a):
    v=0
    for c in a:v=t*v+c
    return v
Z=[1562500,170000000,347000000,115725000,-60931875,10227750,124200,-7200,-2304]
l,h=Q(1,15),Q(1,10)
for i in range(210):
    m=(l+h)/2
    if poly(m,Z)>0:h=m
    else:l=m
assert poly(l,Z)<0<poly(h,Z)
z=I(l,h);p=Q(6,5)+z;g=(z+Q(1,10))*(z+Q(1,10))/z
u=poly(z,[731250,661000,-234075,39780])/poly(z,[10000,364750,299900,-132540,16008])
a=g*(g+1-p)/p
s=(1+p*u)*(1+u)*(1+u)/((1+u)*(1+u)-4*a*u)
k=p*u/s
def F(b):
    v=s*(b-k)
    return s*(1-b)*b*(p-v-g)-(1-v)*(b*(p-v)-g*v)
b=(F(-1)-F(1))/(2*(F(-1)+F(1)-2*F(0)))
v=s*(b-k)
e=(2*k*s-p)/(2*k-p)
assert Q('24.4071166953326723436113999414415962696604296853811')<e.l<e.u<Q('24.4071166953326723436113999414415962696604296853812')
r=2*(s-1)*k/((b-v)*(e-1)*(e-1))
assert int(r.l*10**30)==int(r.u*10**30)
print('slope x 10^30 strictly between',int(r.l*10**30),'and',int(r.u*10**30)+1)
