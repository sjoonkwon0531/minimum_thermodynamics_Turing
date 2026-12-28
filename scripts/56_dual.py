"""Independent reconstruction from the cycle equations, no import of earlier solvers.
The known degree-eight value selects a branch after algebraic elimination.
The global projection theorem is input. No optimization over graphs is claimed by this code.
"""
from fractions import Fraction as Q
from pathlib import Path
import csv
import sympy as sp
from sympy import symbols, Rational, factor_list, discriminant, cancel, Poly, QQ
if not __debug__:raise RuntimeError("enable assertions")
z,b,t,E=symbols('z b t E')
P=Rational(6,5)+z
j=P/2
g=(z+Rational(1,10))**2/z
# t is the passive return ratio. r is the reverse flux on the active path.
r=j*t/(E-t)
# residual forward/reverse flux ratio in the return direction equals t
v=cancel(r+t*(b-j-r))
L=b*(2*j-v)/g
C=cancel(t*(1-b)*(L-b)-(1-v)*(L-v)).as_numer_denom()[0]
def next_factor(F,x,y,n):
    a=factor_list(discriminant(F,x))[1]
    f,=[p for p,k in a if sp.degree(p,y)==n and k==1]
    return f
W=next_factor(C,b,t,4)
G=next_factor(W,t,z,13)
A=next_factor(G,z,E,8)
A=Poly(A,E,domain=QQ).monic()
assert A.is_irreducible and A.count_roots(24,25)==1
print('independent discriminants: degrees',sp.degree(C,b),sp.degree(W,t),sp.degree(G,z),A.degree(),flush=True)
# Polynomials over Q[E] modulo A. Resolve the common repeated roots without numerical root choices.
field=QQ.alg_field_from_poly(A,alias='e')
one,zero,cv=field.one,field.zero,field.convert
e=field.unit
def trim(u):
    while u and u[-1]==zero:u.pop()
    return u
def vec(F,x,vals):
    pol=Poly(F,x,*vals.keys(),domain=QQ)
    out=[zero]*(pol.degree(x)+1)
    for (i,*ii),c in pol.terms():
        val=cv(c)
        for base,n in zip(vals.values(),ii):val*=base**n
        out[i]+=val
    return trim(out)
def repeated(u):
    a=u;b=[cv(i)*u[i] for i in range(1,len(u))]
    while b:
        w=list(a)
        inv=one/b[-1]
        while len(w)>=len(b):
            k=len(w)-len(b);q=w[-1]*inv
            for i in range(len(b)):w[k+i]-=q*b[i]
            trim(w)
        a,b=b,w
    assert len(a)==2
    return -a[0]/a[1]
Z=repeated(vec(G,z,{E:e}))
S=repeated(vec(W,t,{z:Z,E:e}))
B=repeated(vec(C,b,{z:Z,E:e,t:S}))
print('repeated z, return ratio and b recovered by field gcd',flush=True)
J=(cv(Rational(6,5))+Z)/cv(2)
R=J*S/(e-S)
V=R+S*(B-J-R)
L0=B*(J+J-V)*Z/(Z+cv(Rational(1,10)))**2
D=B-V
K=J-D
T=B+V
RS=(B-J)*J/(J+K)
assert (one-V)*(L0-V)==S*(one-B)*(L0-B)
assert (V-RS)*RS==(B-J-RS)*(J+RS)
assert (J+R)*(V-R)==e*R*(B-J-R)
with (Path(__file__).resolve().parents[1]/'data/octic.csv').open() as f:
    rows=list(csv.DictReader(f))
assert Poly(sum(int(a['Q'])*E**int(a['power']) for a in rows),E,domain=QQ).monic()==A
assert sum((cv(int(a['Z']))*Z**int(a['power']) for a in rows),zero)==zero
class I:
    def __init__(self,x,y=None):
        self.a=Q(x);self.b=Q(y) if y is not None else self.a
        assert self.a<=self.b
    def __add__(self,u):
        u=iv(u);return I(self.a+u.a,self.b+u.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,u):return self+(-u)
    def __rsub__(self,u):return -self+u
    def __mul__(self,u):
        u=iv(u);w=[x*y for x in (self.a,self.b) for y in (u.a,u.b)]
        return I(min(w),max(w))
    __rmul__=__mul__
    def __truediv__(self,u):
        u=iv(u);assert u.a*u.b>0
        return self*I(1/u.b,1/u.a)
    def __rtruediv__(self,u):return iv(u)/self
    def roundout(self,n):
        m=10**n
        return I(Q((self.a*m)//1,m),Q(-((-self.b*m)//1),m))
def iv(u):return u if isinstance(u,I) else I(u)
((lo,hi),m),=A.intervals(eps=Rational(1,10**85),inf=24,sup=25)
assert m==1 and A.eval(lo)*A.eval(hi)<0
root=I(lo,hi)
def box(q):
    w=I(0)
    for c in q.to_list():w=w*root+I(Q(int(c.numerator),int(c.denominator)))
    w=w.roundout(42)
    assert w.b-w.a<Q(1,10**36)
    return w
def show(n,w):
    w=w.roundout(16)
    print(n, int(w.a*10**16),int(w.b*10**16),'units 1e-16')
def exp_box(x):
    assert 0<x<10
    a=u=Q(1)
    for i in range(1,91):
        u=u*x/i;a+=u
    return I(a,a+(u*x/91)/(1-x/92))
def ln(w):
    from decimal import Decimal,localcontext
    w=iv(w)
    with localcontext() as c:
        c.prec=70
        v=(Decimal(w.a.numerator)/w.a.denominator).ln()
        i=int(v*10**24)
    l,h=Q(i-1,10**24),Q(i+2,10**24)
    assert exp_box(l).b<w.a<=w.b<exp_box(h).a
    return I(l,h)
z,b,v,l,j,d,k,t,r0,rs=map(box,[Z,B,V,L0,J,D,K,T,R,RS])
assert j.a>Q('.63455') and l.b<Q('1.174') and (2*j-v).a>Q('.529') and d.a>Q('.176')
assert (2*j-1-l).b<0 and z.a>0 and (r0-rs).a>0
for n,w in zip(['z','Rmin','b','V','L','j','d','k','passive share','reservoir share'],[z,1/z,b,v,l,j,d,k,k/j,d/j]):show(n,w)
def check(r):
    # Columns are net-oriented stoichiometries. u is log activity.
    # (nu, forward, reverse, alpha_f, alpha_r), in log activity units
    paths=[((1,-1),j+r,r,(2,1),(3,0)),((-1,1),v-r,b-j-r,(1,0),(0,1)),
           ((-1,0),1-v,1-b,(1,0),(0,0)),((0,1),l-v,l-b,(0,0),(0,1))]
    assert all(x.a>y.b and y.a>0 for _,x,y,_,_ in paths)
    def zero(x):assert -Q('1e-32')<x.a<=0<=x.b<Q('1e-32')
    expected=[[2*j-1,b],[v-2*j,-l]]
    for i in [0,1]:
        zero(sum(n[i]*(x-y) for n,x,y,_,_ in paths))
        zero(sum(x if n[i]==1 else y for n,x,y,_,_ in paths if n[i])-[1,l][i])
        for a in [0,1]:
            zero(sum(n[i]*(x*f[a]-y*g[a]) for n,x,y,f,g in paths)-expected[i][a])
    curv=sum(n[0]*(x*f[0]**2-y*g[0]**2) for n,x,y,f,g in paths)
    zero(curv-(4*j-4*r-1))
    X=I('.1');Y=l*X/z
    zero((2*j-1)*(-l)+b*(2*j-v)-X*Y)
    zero(X*l-Y*(2*j-1)+2*X*Y)
    logs=[ln(x/y) for _,x,y,_,_ in paths]
    fd=logs[0]+logs[1];fv=logs[0]+logs[2]+logs[3]
    ent=sum((x-y)*a for (_,x,y,_,_),a in zip(paths,logs))
    assert (ent-k*fd-d*fv).a<=0<=(ent-k*fd-d*fv).b
    deriv=k*k/((b-j-r)*(v-r))-j*j/(r*(j+r))
    for n,w in zip(['r','Fdir','Fvia','s','slope','curvature'],[r,fd,fv,ent,deriv,curv]):show(n,w)
    return fd,fv,ent,deriv
fd,fv,sf,der=check(r0)
assert (fd-ln(root)).a<=0<=(fd-ln(root)).b and (fv-fd).a<=0<=(fv-fd).b and der.a>0
fd2,fv2,ss,der2=check(rs)
assert der2.a<=0<=der2.b and fv2.a>fv.b and fd2.b<fd.a and ss.b<sf.a
show('relative drop (%)',100*(1-ss/sf))
def psi(w,u):return w*ln((u+w)/(u-w))
def grad(w,u):
    return ln((u+w)/(u-w))+2*w*u/(u*u-w*w),-2*w*w/(u*u-w*w)
a,c=grad(2*j-d,t);p,q=grad(d,2-t);u,w=grad(d,2*l-t)
gh,gb,gv=2*a,-a+p+u+c-q-w,a-p-u+c-q-w
for n,y in zip(['Phi_h','Phi_b','Phi_V'],[gh,gb,gv]):show(n,y)
assert gh.a>Q('7.8') and all(-Q('1.1')<y.a<=y.b<Q('1.1') for y in (gb,gv))
assert ss.b<Q('2.025')<psi(I('1.304'),2).a and psi(I('1.2691'),2).a>Q('1.901')
assert Q('.124')*Q('1.174')<Q('.382')**2
assert Q('.652')-Q('.63455')+Q('.382')<Q('.4')
assert (2*Q('.652')-Q('1.2691'))/(Q('.63455')-Q('.4'))<Q('.15')
assert Q('1.174')*Q('.15')<Q('.529')
print('Matched response, cycle identities and tangent estimates passed.')
