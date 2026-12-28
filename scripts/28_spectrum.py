"""Fixed-wavelength tests and failure modes of a Hessian diagnosis.
Only exact rational and symbolic expressions enter the assertions.
Run with python 28_spectrum.py OUTPUT. No numerical eigensolver is used.
"""
import csv,sys
from fractions import Fraction as F
from pathlib import Path
import sympy as s

def identities():
    x,g,b,K=s.symbols('chi g b K',positive=True)
    a,d,A,B,L=s.symbols('a d A B L',real=True)
    C=s.Matrix([[a-g*b-K*d,b],[-a,-b-K*L]])
    P=C.det()
    # Constant term = leading coefficient and P(1)=0 at a double root.
    aa=(g*b+d)**2/(g*b)
    assert s.cancel(P.subs({L:g*b*b/d,a:aa})-g*b*b*(K-1)**2)==0
    assert s.cancel((aa/b).subs(d,x*(1+g)*b)
                    -4*x*(1+x)-((1+x)*g-x)**2/g)==0
    assert s.cancel((g/(x*(1+g))).subs(g,x/(1+x))-1/(1+2*x))==0
    assert s.cancel(s.diff(P,L).subs(K,1)-(g*b+d-a))==0
    u,v=s.symbols('u v')
    P2=s.Matrix([[A-K*d,u],[v,B-K*L]]).det()
    assert s.cancel(s.diff(P2,K)/(d*L)-(2*K-A/d-B/L))==0
    print('5 symbolic identities passed')

def cases():
    for M in [F(3,2),F(2),F(3),F(5),F(8)]:
        for j in range(1,101):
            x=F(j,100)
            if 1+x>=M: continue
            r0=(M+1+x)/(M-1-x)
            for m in [8,16,32,64]:
                r=r0*(1+F(1,2**m))
                a=(M-1)*r-(M+1); b=r+1
                gamma=(a-x*b)/(2*(1+x))
                d=x*(b+gamma); h=gamma+d; L=b*h/(a-h)
                other=gamma*b/(d*L)
                # Sufficiently small excess is required for the second root.
                yield ['interval',M,x,r,gamma,d,L,other,m]
            q=(1+2*x)**2
            if q>=M: continue
            r=(M+q)/(M-q)
            b=r+1; gamma=b*x/(1+x)
            yield ['continuum',M,x,r,gamma,x*(b+gamma),b/(1+2*x),F(1),0]

def check(row):
    kind,M,x,r,g,d,L,k2,m=row
    a=(M-1)*r-(M+1); b=r+1
    ca=M+1; cb=F(1)
    assert min(d,L,g)>0 and d/(b+g)==x
    assert (a-g)/ca-b/cb<0 and g+d-a<0
    # Direct coefficient comparison against the linearized matrix determinant
    assert g*b==d*L*k2 and (g-a)*L+d*b==-d*L*(1+k2)
    S=M*(r-1)/(r+1)
    if kind=='continuum':
        assert S==(1+2*x)**2 and S>1+2*x and k2==1
    else:
        assert S>1+x and 0<k2<1
        K=(1+k2)/2
        assert (g+K*d-a)*(b+K*L)+a*b<0
        assert (r*(M-1-x)/(M+1+x)-1)==F(1,2**m)

def controls():
    # Single species exchanged on two channels at unit activity, r=7, M=2.
    r=7; lam=r+1; d=4; J=2*(r-1)-lam
    assert J==d>0 and F(lam,lam+d)*2*F(r-1,r+1)==1
    # Add one passive spectator with unit exchange and unit mobility.
    B=s.diag(J-d,-2)
    for H,n in [(s.diag(0,1),1),(s.diag(1,0),2)]:
        assert H.rank()==B.rank()==1 and len((B*H).nullspace())==n
    # Two-species example with a concentration factor phi_A^2.
    # At H_AA=1/2 its activity order is four. At zero slope the extra
    # derivative no longer factors through the chemical potentials.
    t,K=s.symbols('t K')
    G=(s.Matrix([[-s.Rational(13,4)-K/4,3],[3,-3-3*K]])*s.diag(t,1)
       +s.Matrix([[2,0],[-2,0]]))
    A=G.subs(t,s.Rational(1,2))
    assert s.simplify(A.det()-s.Rational(3,8)*(K-1)**2)==0
    assert A.trace().subs(K,0)<0 and A.trace().diff(K)<0
    assert G.det().subs({K:1,t:0})==-6
    assert 2*F(1,3)<1<4*F(1,3)*F(13,14)
    # Pure Hessian zero: mode k^2=1 at upper edge, unstable at any smaller K.
    assert s.expand((-1-K)*(K-1))==1-K**2
    # Oscillatory and positive real growth with positive determinant, S2.
    R=s.Rational
    J=s.Matrix([[R('-0.801664'),1],[R('0.800664'),-1]])
    kap=s.Matrix([[R('1.0001'),R('0.900332')],[R('0.900332'),R('0.810698')]])
    assert kap.det()>0
    for k in (0,300,500):
        C=(J-k*s.eye(2)/10**7)*(s.eye(2)+k*kap)
        assert C.det()>0 and (C.trace()>0)==(k>0)
        if k: assert (C.trace()**2-4*C.det()<0)==(k==300)
    print('Equality, two singular alignments, concentration law, band edge and S2 growth tests passed')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    identities(); controls()
    dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
    counts={'interval':0,'continuum':0}
    with (dest/'spectrum.csv').open('w',newline='') as h:
        w=csv.writer(h)
        w.writerow('spectrum M chi r gamma dA dB other_root interval_excess_exponent'.split())
        for row in cases():
            check(row);w.writerow(row);counts[row[0]]+=1
    print(counts)
