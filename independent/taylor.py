"""Verify both near-critical sign exclusions without Bernstein coefficients.
Integer Taylor-box lower bounds. No archived data files or imports from the main solver.
"""
import sympy as sp
if not __debug__:raise RuntimeError("assertions required")
from fractions import Fraction as Q
from math import comb,lcm
from itertools import product
z,b,v=sp.symbols('z b v')
P=sp.Rational(6,5)+z
D=(z+sp.Rational(1,10))**2
A=(1-v)*(b*(P-v)*z-D*v)
B=(1-b)*b*((P-v)*z-D)
def polynomial(h):
    E=sp.Rational(h)**2
    return sp.Poly(P*(E-1)*A*B-2*(E*B-A)*(b*A-v*B),z,b,v)
def cube(p,box):
    # coefficients of p(center + radius*t), up to one common positive multiplier
    for j,(lo,hi) in enumerate(box):
        n=max(ind[j] for ind in p); u=(hi+lo)/2;w=(hi-lo)/2
        d=lcm(u.denominator,w.denominator);a=int(u*d);r=int(w*d)
        out={}
        for ind,y in p.items():
            for k in range(ind[j]+1):
                key=ind[:j]+(k,)+ind[j+1:]
                out[key]=out.get(key,0)+comb(ind[j],k)*r**k*a**(ind[j]-k)*d**(n-ind[j])*y
        p=out
    return p
def split(p,j):
    # t_j -> (s +/- 1)/2
    n=max(ind[j] for ind in p)
    left={};right={}
    for ind,y in p.items():
        e=ind[j]; a=y<<(n-e)
        for k in range(e+1):
            key=ind[:j]+(k,)+ind[j+1:]
            t=a*comb(e,k)
            left[key]=left.get(key,0)+(-t if (e-k)%2 else t)
            right[key]=right.get(key,0)+t
    return left,right
def cover(poly,box):
    mul,p=poly.clear_denoms(convert=True);assert mul>0
    stack=[(cube({i:int(x) for i,x in p.terms()},box),0)]
    count=depth=0
    while stack:
        a,d=stack.pop()
        count+=1;depth=max(depth,d)
        if a[(0,)*len(box)]<=0:raise ArithmeticError("nonpositive centre")
        # worst case of each monomial on [-1,1]^3
        if a[(0,)*len(box)]>sum(abs(x) for i,x in a.items() if any(i) and (x<0 or any(k%2 for k in i))):continue
        if d>130 or count>2000000:raise ArithmeticError("unresolved")
        j=max(range(len(box)),key=lambda j:sum(abs(x)*i[j] for i,x in a.items()))
        stack.extend((c,d+1) for c in split(a,j))
    print('strictly positive. boxes',count,'depth',depth,flush=True)
for H,end in [('4.940356',Q(1,15)),('4.9403559280008026',Q(9,100))]:
    print(H,end,flush=True)
    cover(polynomial(H),[(Q(1,20),end),(Q(88,100),Q(95,100)),(Q(65,100),Q(82,100))])
# Test the simple-network gap on a *single* rectangle in (z,b).
# Here b is only the unit interpolation coordinate, not a flux.
j=P/2+b*(sp.Rational(69,100)-P/2)
g=D/z
h=2*j-P
D0=(3*j-g)**2/4+h*(2*j+g)
A0=sp.Poly(sp.cancel(z**2*((1+j)**2*(D0+j*g)-29*(1-j)**2*D0)),z,b)
print('simple network gap')
cover(A0,[(Q(6,1000),Q(18,100)),(Q(0),Q(1))])
