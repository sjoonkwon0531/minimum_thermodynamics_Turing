"""Rational reconstruction and falsification controls, independent of solver code."""
from fractions import Fraction as Q
import sympy as s
if not __debug__:raise RuntimeError('enable assertions')
x=Q(1,10)
def poly(t,a):
    v=0
    for c in a:v=v*t+c
    return v
Z=[1562500,170000000,347000000,115725000,-60931875,10227750,124200,-7200,-2304]
A=[19199329964,-1078917046595,21282663028852,-181569806633538,692050878561816,-1724136657647859,3522265363531584,-3934880180711424,1504591950643200]
def isolate(coeff,l,h,digits):
    m=10**digits;l=int(l*m);h=int(h*m)
    assert poly(Q(l,m),coeff)<0<poly(Q(h,m),coeff)
    while h-l>1:
        c=(l+h)//2
        if poly(Q(c,m),coeff)>0:h=c
        else:l=c
    return Q(l,m),Q(h,m)
z,zh=isolate(Z,Q(1,15),x,38)
e,eu=isolate(A,24,25,60)
def lowerlog(t):
    y=(t-1)/(t+1)
    assert 0<=y<1
    a=2*sum(y**(2*i+1)/(2*i+1) for i in range(30))
    return a,a+2*y**61/(61*(1-y*y))
def log(t,ix):
    return 4*lowerlog(Q(2))[ix]+lowerlog(t/16)[ix]
assert Q('3.1948747576138631')<log(e,0)<log(eu,1)<Q('3.1948747576138632')
assert Q('14.4678071035852941108')<1/zh<1/z<Q('14.4678071035852941109')
# Recover the double-root parametrization, round b,V and then re-balance
# both returns exactly, so the numerical root need not be exact.
P=1+2*x+z; g=(x+z)**2/z; j=P/2
u=poly(z,[731250,661000,-234075,39780])/poly(z,[10000,364750,299900,-132540,16008])
a=g*(g+1-P)/P
S=(1+P*u)*(1+u)**2/((1+u)**2-4*a*u)
k=P*u/S
def F(b):
    v=S*(b-k)
    return S*(1-b)*b*(P-v-g)-(1-v)*(b*(P-v)-g*v)
b0=(F(-1)-F(1))/(2*(F(-1)+F(1)-2*F(0)))
b=round(b0,34);V=round(S*(b0-k),34);L=b*(P-V)/g
sigma=(1-V)*(L-V)/((1-b)*(L-b))
r=(sigma*(b-j)-V)/(sigma-1)
cf,cr=j+r,r
pf,pr=b-cf,V-cr
af,ar=1-V,1-b
bf,br=L-V,L-b
assert min(cf,cr,pf,pr,af,ar,bf,br)>0
assert cf+pf+ar==cr+pr+af==1
assert cf+pf+br==cr+pr+bf==L
E=cf*pr/(cr*pf)
assert E==cf*af*bf/(cr*ar*br) and E>1
assert e<E<eu and E<Q('4.9403559280008027')**2
p=-1+2*(cf-cr);n=(2*(cf-cr)-V)/L
assert p<L and b*n-p==x*x/z and p*x/z-x==2*x*x/z and 1/z<15
print('rational upper exp(F) within 10^-60 of isolated root')
for y in ['z','u','b','V','L','r','cf','cr','pf','pr','af','ar','bf','br','E']:
    print(y,globals()[y])
# Two extra channels of different ratios, both sections of a passive return.
# Passive edge of flux fraction eps in forward direction, eps/2 in reverse
# would double the driving cost ratio even at vanishing flux. Instead halve
# forward flow relative to reverse on a rare channel while keeping totals.
for i in range(1,21):
    v=Q(1,10**i)
    for forward,reverse in [(v/2,v),(v,v/2)]:
        q1=E*forward/reverse;q2=E*(1-forward)/(1-reverse)
        assert q1>1 and q2>1
        if forward<reverse:
            assert E<max(q1,q2)<E*(1+v) and q1==E/2
        else:
            assert max(q1,q2)==2*E
print('40 passive splits verified, including finite bias on vanishing channels')
# Direct polynomial checks without the stationarity resultant
t=s.Symbol('t')
for p in (7,17,41):
    pairs=s.Poly(poly(t,A),t,modulus=p).factor_list()[1]
    assert all(m==1 for _,m in pairs)
    ds=sorted(f.degree() for f,m in pairs)
    assert ds=={7:[8],17:[1,2,5],41:[1,7]}[p]
    print(p,ds)
# Remainder certificate in Q[z]/(Z). Verify stationarity from the opposite direction.
QZ=s.Poly(poly(t,Z),t,domain=s.QQ)
def reduceQ(f):
    n,d=s.cancel(f).as_numer_denom()
    return (s.Poly(n,t,domain=s.QQ)*s.invert(s.Poly(d,t,domain=s.QQ),QZ)).rem(QZ).as_expr()
w=s.Symbol('w')
P=1+2*x+t;g=(x+t)**2/t
S=(1+P*w)*(1+w)**2/((1+w)**2-4*g*(g+1-P)*w/P)
R=s.cancel((2*w-1)*S/(2*w-S))
ut=reduceQ(poly(t,[731250,661000,-234075,39780])/poly(t,[10000,364750,299900,-132540,16008]))
Et=reduceQ(R.subs(w,ut))
assert reduceQ(poly(Et,A))==0
for q in [w,t]:assert reduceQ(s.diff(R,q).subs(w,ut))==0
print('reverse substitution and both derivatives vanish modulo Z')
# The exclusion has to fail if the purported lower cap is moved just above the root.
P=1+2*x+z
def T(H):
    E=H**2
    return P*(E-1)*sigma-2*(E-sigma)*(b*sigma-V)
assert T(Q('4.9403559280008026'))>0>T(Q('4.9403559280008027'))
print('negative control: T changes sign across the two adjacent caps at a rational point')
# Perturb both exponents at fixed aggregate totals. Passive return becomes inhibitory.
k=b-V/sigma
for i in range(3,16):
    eta=Q(1,10**i)
    j2=j+eta*(b-V)/2
    r2=(sigma*(b-j2)-V)/(sigma-1)
    c,d=j2+r2,r2
    f,h=b-c,V-d
    assert min(c,d,f,h)>0 and f<h and c>d
    assert (2-eta)*(c-d)-eta*(f-h)==P
    assert sigma*f/h==1
    val=c*h/(d*f)
    assert val==c*sigma/d and val>E
    assert val-E==k*(sigma-1)*(j2-j)/((k-j)*(k-j2))
    assert eta<=6*(val-E)
    print('inhibition',i,'slope',format(float((val-E)/eta),'.9f'),'within slab',val<=Q('4.941')**2)
