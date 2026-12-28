"""Independent exact interval audit of the derivative bounds used in B12.
No root finder, optimizer or importing the value-certificate implementation.
"""
import sympy as S
from fractions import Fraction as Q
from itertools import product
x,h,r=S.symbols('x h r')
vars=(x,h,r)
z=1-2*x-h
D=z-x*x+z*(1-h/2)
L=z-x*x-r*D
W=(1-h)*z+x*x
N=L+(1-r)**2*W
M=2-(4-h)*r
U=(z-x*x)/D
assert S.cancel(S.diff(U,h,2)*D**3-(2*D.diff(h)*(D+(z-x*x)*D.diff(h))-(z-x*x)*D.diff(h,2)*D))==0
assert S.cancel((1-r)*W+L-z*(1-h/2)*(2-3*r))==0
def cert():
    tests=[(D,'.15','.2'),(D.diff(h),'-2.2','-2'),(D+(z-x*x)*D.diff(h),'0','.3'),
           (M,'1.97','2.01'),((1-r)**2*W,'.31','.38'),(-L.diff(h),'.987','1.01')]
    for f,cut1,cut2 in [(M,['.006','4'],'1'),(N,['2.2','1'],'5')]:
        for u,b in zip((h,r),cut1):
            tests.append((f.diff(u),'-'+b,b))
            for v in (h,r):tests.append((f.diff(u,v),'-'+cut2,cut2))
    polys=[([(k,Q(int(a.p),int(a.q))) for k,a in S.Poly(f,*vars,domain=S.QQ).terms()],Q(lo),Q(hi)) for f,lo,hi in tests]
    # All coordinates nonnegative. Enclose every monomial at both corners.
    def verify(box):
        powers=[[tuple(q**j for j in range(6)) for q in pair] for pair in box]
        for terms,lo,hi in polys:
            b=c=0
            for (i,j,k),a in terms:
                u,v=[a*powers[0][m][i]*powers[1][m][j]*powers[2][m][k] for m in (0,1)]
                b+=min(u,v);c+=max(u,v)
            if not (lo<=b<=c<=hi):return False
        return True
    def split(box,depth):
        x0,h0=box[0][0],box[1][0]
        if h0>1-2*x0-x0*x0:return 0
        if verify(box):return 1
        assert depth<24,box
        i=depth%3
        u,v=box[i];mid=(u+v)/2
        return sum(split(box[:i]+[p]+box[i+1:],depth+1) for p in ((u,mid),(mid,v)))
    count=split([(Q('.41'),Q('.414214')),(Q(0),Q('.012')),(Q(0),Q('.006'))],0)
    assert Q('.414214')**2+2*Q('.414214')>1
    assert 4/Q('1.97')+1/Q('.31')<Q('5.3') and Q('2.2')/Q('.31')<Q('7.1')
    bound=1/Q('1.97')+(4/Q('1.97'))**2+5/Q('.31')+(Q('2.2')/Q('.31'))**2
    assert bound<80 and 2*bound<1/(6*Q('.012')**2)
    print('interval boxes',count,'polynomial inequalities per box',len(polys),'max absolute Hessian entry bound',float(bound))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    cert()
