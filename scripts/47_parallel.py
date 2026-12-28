"""Finite separation of the unrestricted and simple two-species classes."""
from fractions import Fraction as F

def witness(z,b,V,r):
    x=F(1,10);g=(x+z)**2/z;P=1+2*x+z
    j=P/2;L=b*(P-V)/g
    assert 0<r<V<b<min(1,L) and j+r<b
    D=b-j-r
    p=2*j-1;q=1;n=(2*j-V)/L
    assert p>2*x and b*n*z==(x+z)**2 and q==(p-2*x)/z
    assert p<L # unit diagonal thermodynamic response suffices
    r1=(j+r)*(V-r)/(r*D)
    r2=(j+r)*(1-V)*(L-V)/(r*(1-b)*(L-b))
    assert min(r1,r2)>1
    return max(r1,r2)
def upper():
    pairs=[['.07','.917','.74','.175'],['.06912','.91628','.7393','.17427'],['.0691189751729678608562144117219','.9162769275867461696368174758023','.7393080004981088077561037235407','.1742704164986377459124636514311']]
    return [(1/F(row[0]),witness(*map(F,row))) for row in pairs]
def certificate():
    import sympy as s
    from math import comb
    z,v=s.symbols('z v')
    j0=s.Rational(3,5)+z/2
    j=j0+v*(s.Rational(69,100)-j0)
    g=(z+s.Rational(1,10))**2/z
    D=(3*j-g)**2/4+2*(j-j0)*(2*j+g)
    f=s.Poly(s.cancel(z**2*((1+j)**2*(D+j*g)-29*(1-j)**2*D)),z,v)
    def check(a,b):
     p=s.Poly(f.as_expr().subs(z,a+z*(b-a)),z,v)
     n,m=p.degree_list()
     d={(k,l):F(x) for (k,l),x in p.terms()}
     return min(sum(c*F(comb(i,k),comb(n,k))*F(comb(j,l),comb(m,l)) for (k,l),c in d.items() if k<=i and l<=j) for i in range(n+1) for j in range(m+1))
    for a,b in zip([6,10,20,30,40,50,60,70,80,100],[10,20,30,40,50,60,70,80,100,180]):
        c=check(F(a,1000),F(b,1000))
        assert c>F(1,100000)
        print(a,b,c)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    from importlib import import_module
    cert=import_module('34_frontier')
    assert upper()[0][1]==F(18306,749)
    for y,E in upper():
        print('ratio',y,'exp(Fc)',E,'log cost upper',cert.fmt(cert.log_interval(E)[1],10,True))
    y,E=upper()[-1]
    assert y<15 and E<F('4.9403559280008027')**2
    print("F interval",cert.fmt(cert.log_interval(F('4.9403559280008026')**2)[0],16),cert.fmt(cert.log_interval(E)[1],16,True))
    certificate()
