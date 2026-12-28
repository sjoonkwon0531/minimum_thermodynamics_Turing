"""Derive the stationary octic, with independent number-field substitutions.
Only exact operations are used to select the root. Conditions for applying the
stationarity equations are proved in the Supplemental Material.
"""
import sympy as s
from pathlib import Path
import csv,sys
def run(dest):
    z,u,E,b,V,S,k,P,g,j=s.symbols('z u E b V S k P g j')
    # Quadratic in b, fixing k=b-V/S, S, and z.
    form=S*(1-b)*b*(P-V-g)-(1-V)*(b*(P-V)-g*V)
    F=s.Poly(form.subs(V,S*(b-k)),b)
    fac=S*k-S+1
    assert s.expand(F.LC()-S*(fac-g*(S-1)))==0
    disc=fac*(fac*(P+S*k)**2+4*S**2*g*k*(g+1-P))
    assert s.expand(F.discriminant()-disc)==0
    rr=S*(k-j)/(S-1)
    assert s.cancel(S*(b-j-rr)-(b-k)*S+rr)==0
    assert s.cancel(S*(j+rr)/rr-(S*k-j)/(k-j))==0
    a=g*(g+1-P)/P
    sv=(1+P*u)*(1+u)**2/((1+u)**2-4*a*u)
    assert s.cancel(disc.subs(k,P*u/S).subs(S,sv))==0
    cost=(2*u-1)*(1+P*u)*(1+u)**2/(((2-P)*u-1)*(1+u)**2-8*a*u**2)
    assert s.cancel(((S*k-j)/(k-j)).subs({k:P*u/S,j:P/2}).subs(S,sv)-cost)==0
    p=s.Rational(6,5)+z
    gg=(s.Rational(1,10)+z)**2/z
    cost=s.cancel(cost.subs({P:p,g:gg}))
    n,d=cost.as_numer_denom()
    Fz=s.diff(n,z)*d-n*s.diff(d,z)
    Fu=s.diff(n,u)*d-n*s.diff(d,u)
    # Remove only factors whose sign is fixed in the interior.
    f=s.cancel(Fz/(z*u**2*(1+u)**2*(2*u-1)))
    G=s.cancel(Fu/(z**2*u*(1+u)*(5*z+6)))
    f=s.Poly(f,u,z,domain=s.QQ).primitive()[1].as_expr()
    G=s.Poly(G,u,z,domain=s.QQ).primitive()[1].as_expr()
    print('first order multipliers',s.factor(s.cancel(Fz/f)),s.factor(s.cancel(Fu/G)))
    print('stationary polynomials',f,G)
    res=s.resultant(f,G,u)
    print('resultant',s.factor(res))
    Z,=[t for t,m in s.factor_list(res)[1] if s.degree(t,z)==8]
    assert s.count_roots(Z,s.Rational(1,20),s.Rational(9,100))==1
    # Above z=1/15 all positive-degree Taylor coefficients are positive.
    assert all(c>0 for c in s.Poly(Z.subs(z,z+s.Rational(1,15)),z).all_coeffs()[:-1])
    rl=s.Rational('14.4678071035852941108');ru=s.Rational('14.4678071035852941109')
    assert Z.subs(z,1/ru)<0<Z.subs(z,1/rl)
    print('threshold ratio between',rl,ru)
    H=s.Poly(Z,z,domain=s.QQ).monic()
    def mod(t):return s.Poly(t,z,domain=s.QQ).rem(H)
    def red(t):
        r,bottom=s.cancel(t).as_numer_denom()
        return (mod(r)*mod(bottom).invert(H)).rem(H)
    r0=s.prem(G,f,u)
    A,B=s.Poly(r0,u).all_coeffs()
    U=red(-B/A)
    for w in [f,G]:assert mod(w.subs(u,U.as_expr())).is_zero
    e=red(cost.subs(u,U.as_expr()))
    print('u(z)',s.factor(U.as_expr()))
    print('E(z)',s.factor(e.as_expr()))
    top=-25703386963875*z**3-27946528467300*z**2+10079928690480*z-1542418478208
    bot=90806000000*z**4+1251442631125*z**3-3863009630300*z**2+1084261913280*z-97370999688
    assert red(top/bot)==e
    assert s.expand(n+250*z**2*(5*z+6)*(2*u-1)*(1+p*u)*(1+u)**2)==0
    assert s.cancel(d+250*z**2*(5*z+6)*(((2-p)*u-1)*(1+u)**2-8*a.subs({P:p,g:gg})*u**2))==0
    # Independent reconstruction of balanced fluxes in the quotient field.
    # These are identities at the algebraic root, not interval sign tests.
    def ref(v):return red(v).as_expr()
    uu=U.as_expr()
    ss=ref(sv.subs({P:p,g:gg,u:uu}))
    kk=ref(p*uu/ss)
    b0=ref(-F.nth(1).subs({S:ss,k:kk,P:p,g:gg})/(2*F.nth(2).subs({S:ss,k:kk,P:p,g:gg})))
    v0=ref(ss*(b0-kk))
    l0=ref(b0*(p-v0)/gg)
    r0=ref(ss*(kk-p/2)/(ss-1))
    assert ref(ss*(1-b0)*(l0-b0)-(1-v0)*(l0-v0))==0
    assert ref(ss*(b0-p/2-r0)-(v0-r0))==0
    assert ref(e.as_expr()*r0-ss*(p/2+r0))==0
    q=s.Poly(s.primitive(s.resultant(Z,E-e.as_expr(),z),E)[1],E,domain=s.ZZ)
    if q.LC()<0:q=-q
    assert q.degree()==8 and mod(q.as_expr().subs(E,e.as_expr())).is_zero
    assert q.is_irreducible
    print('Q(E)',q.as_expr())
    assert q.eval(24)<0 and all(i>0 for i in s.Poly(q.as_expr().subs(E,E+24),E).all_coeffs()[:-1])
    lo=s.Rational(24);hi=s.Rational(25)
    assert q.eval(hi)>0
    for _ in range(210):
        mid=(lo+hi)/2
        if q.eval(mid)<0:lo=mid
        else:hi=mid
    print('certified interval',lo,hi)
    print('E (rounded)',s.N(lo,58))
    print('ln E (display only)',s.N(s.log(lo),50))
    with (dest/'octic.csv').open('w',newline='') as out:
        w=csv.writer(out);w.writerow(['power','Q','Z'])
        for i in range(9):w.writerow([i,q.nth(i),s.Poly(Z,z).nth(i)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(Path(sys.argv[1]))
