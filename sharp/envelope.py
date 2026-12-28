"""Rational uniform leakage bound. Positive Bernstein basis on three intervals, exact scalar quadratic on the fourth."""
from fractions import Fraction as Q
import sympy as sp
from math import comb,lcm
from itertools import product
import numpy as np
import sys
if not __debug__: raise RuntimeError('assertions are required')
z,b,v=sp.symbols('z b v')
P=sp.Rational(6,5)+z
D=(z+sp.Rational(1,10))**2
A=(1-v)*(b*(P-v)*z-D*v)
B=(1-b)*b*((P-v)*z-D)
W=(b-v)*A*B
linear=2*B*(b*A-v*B)-P*A*B
zero=P*A*B-2*A*(b*A-v*B)
dom=[(4,10),(82,97),(49,85)]
sz=(4,5,5)
def bern():
    # all tensors use the same denominator
    polys=[sp.Poly(f,z,b,v) for f in (zero,linear,W)]
    out=np.zeros(tuple(x+1 for x in sz)+(3,),dtype=object)
    for a,p in enumerate(polys):
        for idx,c in p.terms():
            m=10**10*c
            assert m.is_Integer and all(i<=j for i,j in zip(idx,sz))
            out[idx+(a,)]=int(m)
    for t,n in enumerate(sz):
        lo,hi=dom[t]
        m=lcm(*(comb(n,i) for i in range(n+1)))
        weights=np.array([[100**(n-k)*sum(comb(k,r)*lo**(k-r)*(hi-lo)**r*comb(i,r)*(m//comb(n,r)) for r in range(min(i,k)+1)) for k in range(n+1)] for i in range(n+1)],dtype=object)
        out=np.moveaxis(np.tensordot(weights,out,axes=(1,t)),0,t)
    return out
def pair(n):
    a=np.array([[comb(i,k)<<(n-i) if k<=i else 0 for k in range(n+1)] for i in range(n+1)],dtype=object)
    return a,a[::-1,::-1]
splits=[pair(i) for i in sz]
base=bern()
low=Q('24.4071166953326723436113999414415962696604296853811')
high=low+Q(1,10**49)
def build(h,C):
    # t=(E-e)/(h-low). certify (C W (E-1)(E-e) - N(E))>=0
    delta=h-low
    a,b,c,d,e,f=low,high,C*(low-1)*delta,delta,C*delta**2,Q(1)
    m=lcm(*(x.denominator for x in (a,b,c,d,e,f)))
    L=np.array([[m,int(a*m),0],[m,int(b*m),0],[0,int(d*m),-int(c*m)],[0,0,int(e*m)]],dtype=object)
    return base@L.T
def classify(w):
    if max(w[:,:,:,2].flat)<=0:return 1
    for x,y,u,a in w.reshape(-1,4):
        c=-max(x,y)
        if c<0 or c+a<u:return 0
        if a>0 and u>0:
            if u>=2*a:
                if c+a<u:return 0
            elif 4*c*a<u*u:return 0
    return 2
def run(h,C,core=None):
    # A common positive scaling for each arithmetic block suffices.
    stk=[(build(h,C),0,[(Q(i,100),Q(j,100)) for i,j in dom])]
    n=dep=cut=local=outside=0
    while stk:
        w,k,box=stk.pop();n+=1;dep=max(dep,k)
        (l,r),(bl,bh),(vl,vh)=box
        # P-v-g=1-v-.01/z. All feasible boxes have this positive.
        if bh-vl<Q(1,20) or r*(1-vl)<=Q(1,100):
            outside+=1;continue
        if core and all(lo<=aa and bb<=hi for (lo,hi),(aa,bb) in zip(core,box)):
            # Endpoint monotonicity for the entire core is certified independently in sharp.py.
            local+=1;continue
        t=classify(w)
        if t==1:cut+=1
        if not t:
            if k>230 or n>400000: raise ArithmeticError(('unresolved',k,n,box))
            j=[1,2,0][k%3]
            x,y=box[j];mid=(x+y)/2
            for a,sub in zip(splits[j],[(x,mid),(mid,y)]):
                stk.append((np.moveaxis(np.tensordot(a,w,axes=(1,j)),0,j),k+1,box[:j]+[sub]+box[j+1:]))
    print('cap',str(h),'C',str(C),'nodes',n,'depth',dep,'slope exits',cut,'outside',outside,'core',local,flush=True)
if __name__=='__main__':
    run(Q(sys.argv[1])**2,Q(sys.argv[2]))
