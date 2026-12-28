"""Positive polynomial over the local box by exact tensor Bernstein subdivision."""
from math import comb,lcm
from itertools import product
from fractions import Fraction as F

import sympy as s
def initial(H,cut):
    z,b,V=s.symbols('z b V')
    x=s.Rational(1,10);P=1+2*x+z;W=(x+z)**2
    E=s.Rational(H)**2
    A=(1-V)*(b*(P-V)*z-W*V)
    B=(1-b)*b*((P-V)*z-W)
    T=s.Poly(P*(E-1)*A*B/2-(E*B-A)*(b*A-V*B),z,b,V)
    assert T.degree_list()==(4,4,4)
    a=[F(T.nth(*e)) for e in product(range(5),repeat=3)]
    for lo,hi in [(5,cut),(88,95),(65,82)]:
        l=F(lo,100);d=F(hi-lo,100)
        matrix=[[sum(F(comb(i,k)*comb(m,k),comb(4,k))*l**(m-k)*d**k for k in range(min(m,i)+1)) for m in range(5)] for i in range(5)]
        a=[sum(a[m*25+t]*matrix[i][m] for m in range(5)) for t in range(25) for i in range(5)]
    g=lcm(*(v.denominator for v in a))
    return [int(g*v) for v in a]
def split(a):
    # Rotate the first axis to the back and multiply all coefficients by 16.
    b=[];c=[]
    for t in range(25):
        x,y,z,u,v=a[t::25]
        p=x+4*y+6*z+4*u+v
        b.extend((16*x,8*(x+y),4*(x+2*y+z),2*(x+3*y+3*z+u),p))
        c.extend((p,2*(y+3*z+3*u+v),4*(z+2*u+v),8*(u+v),16*v))
    return b,c
def test(h,cut=9):
    todo=[(initial(h,cut),0)];n=0;d=0
    while todo:
        a,k=todo.pop();n+=1;d=max(k,d)
        if min(a)>0:continue
        assert k<120 and min(a[::124])>0,(n,k)
        todo.extend((p,k+1) for p in split(a))
    print('strictly positive, H',h,'boxes',n,'maximum depth',d)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    test('4.9403559280008026')
    test('4.940356',F(20,3))
