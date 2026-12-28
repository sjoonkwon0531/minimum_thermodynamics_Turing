"""Rational tests for both norm restoration arguments. No float tolerances."""
from fractions import Fraction as Q
from itertools import product
from importlib import import_module
from random import Random
import sympy as S
old=import_module('35_attacks')
rng=Random(99186)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(a):return sum(map(abs,a))
def restore(rows,w,U,dq):
    ns=S.Matrix(rows).nullspace()
    d=list(map(Q,ns[0]))
    if dot(dq,d)<0:d=[-x for x in d]
    assert norm(d)>0 and norm(w)<=U
    # First intersection with a facet of the l1 ball.
    t=min((U-dot(w,v))/dot(d,v) for v in product((-1,1),repeat=len(d)) if dot(d,v)>0)
    a=[x+t*y for x,y in zip(w,d)]
    assert t>=0 and norm(a)==U and dot(a,dq)>=dot(w,dq)
    assert all(dot(row,a)==dot(row,w) for row in rows)
    return a
directions=[(1,-1),(-1,0),(0,1)]
def compress():
    count=0
    while count<300:
        net=rng.randint(-9,9)
        G=[old.pair(net) for i in range(3)]
        A=[sorted([e for e in g if old.active(e)],key=lambda e:-abs(old.current(e))) for g in G]
        if sum(map(len,A))<3:continue
        keep=[l[0] for l in A if l]
        keep.extend([e for a in A for e in a[1:]][:3-len(keep)])
        out=[];slots=[];cols=[];ini=[]
        for i,g in enumerate(G):
            retained=[e[:2]+[Q(0),Q(0)] for e in A[i] if any(e is j for j in keep)]
            other=[e for e in g if not any(e is j for j in keep)]
            new=retained[:]
            if other:
                b=old.total(other)
                for a in retained:
                    if old.ratio(a)==old.ratio(b):
                        a[0]+=b[0];a[1]+=b[1];break
                else:new.append(b)
            out.append(new)
            assert old.total(new)==old.total(g)
            for k,e in enumerate(retained):
                j=old.current(e);slots.append(e)
                cols.append([j*d for d in directions[i]])
                ini.append([v/j if k==0 and j else Q(0) for v in old.stats(g)[4:]])
        for c in range(2):
            U=sum(old.stats(g)[c+2] for g in G)
            sols=restore(list(zip(*cols)),[v[c] for v in ini],U,[Q(0)]*3)
            for a,b in zip(slots,sols):a[c+2]=b
            for l in range(2):
                def value(g):return sum(old.stats(p)[4+c]*d[l] for p,d in zip(g,directions))
                assert value(G)==value(out)
        assert sum(map(len,out))<=6 and old.cap(out)<=old.cap(G)
        count+=1
    print(count,'balanced networks, full feedback columns and individual absolute orders preserved')
def collision(i):
    x=Q(1,10);z=Q(1,5);y=1/z;e=Q(i,1000);f=1-e;j=f-e
    P=1+2*x+z;g=(x+z)**2/z;n=g/f
    m=(n+e)/j;u=(P-n-e)/j;frac=Q(99,100)
    w=[m,Q(0),-u,Q(0)];M=norm(w)/frac
    assert m>0 and u>0 and M<2+2*x
    def split(v):
        a=f*(1-frac)/2;b=e*(1-frac)/2
        return [[frac*f,frac*e,v/frac,0],[a,b/2,0,0],[a,3*b/2,0,0]]
    G=[split(m),split(-u),[[f,e,0,0]]]
    assert all(old.ratio(old.total(k[1:]))==old.ratio(k[0]) for k in G[:2])
    s=(x+z)/f
    # p - as, n - sq and q - yp in this order.
    rows=[[j,-s*j,-j,s*j],[j,-s*j,0,0],[-y*j,j,y*j,0]]
    a,b,c,d=restore(rows,w,M,[0,j,0,0])
    p=-1+j*(a-c);cross=f+j*(b-d);n=j*a-e;q=1+j*b
    assert p-s*cross==x and n==s*(q+x*y) and q==y*(p-2*x) and q>=1
    assert (p-x)*(q+x*y)==cross*n
    assert old.cap([[ [f,e,a,b] ],[ [f,e,c,d] ],[ [f,e,0,0] ]])<=old.cap(G)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    compress()
    for i in range(1,101):collision(i)
    print(100,'double-coincidence fixtures, exact total order and contact restored')
