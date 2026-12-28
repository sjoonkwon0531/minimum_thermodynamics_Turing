"""Counterexample search, exact compression, and independent perturbations."""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random
from math import sqrt,log,tanh,expm1
from pathlib import Path
import sys
from bulk import capped,ceiling
rng=Random(291205)
def ratio(e):return e[0]/e[1]
def current(e):return e[0]-e[1]
def active(e):return e[2]!=0 or e[3]!=0
def total(g):
    return [sum(e[0] for e in g),sum(e[1] for e in g),Q(0),Q(0)]
def stats(g):
    return total(g)[:2]+[sum(abs(e[k]) for e in g) for k in (2,3)]+[sum(e[k]*current(e) for e in g) for k in (2,3)]
def compress(g):
    a=sorted([e for e in g if active(e)],key=lambda e:-abs(current(e)))
    if not a:return [total(g)]
    if len(a)==1:
        return a+[total(part) for part in ([e for e in g if ratio(e)<ratio(a[0])],[e for e in g if ratio(e)>ratio(a[0])]) if part]
    out=[a[0].copy(),a[1].copy()]
    rest=[e for e in g if e not in a[:2]]
    if rest:
        b=total(rest)
        for e in out:
            if ratio(e)==ratio(b):
                e[0]+=b[0];e[1]+=b[1];break
        else:out.append(b)
    j,k=map(current,out[:2])
    for col in [2,3]:
        u=sum(abs(e[col]) for e in g)
        v=sum(e[col]*current(e) for e in g)
        for s,t in product([-1,1],repeat=2):
            if s*j==t*k:continue
            y=(v-u*t*k)/(s*j-t*k)
            if 0<=y<=u:
                out[0][col]=s*y
                out[1][col]=t*(u-y)
                break
        else:assert not v and not j and not k;out[0][col],out[1][col]=u,0
    return out
def cap(graph):
    a=Q(1)
    for g in graph:
        for e,f in combinations(g,2):
            if active(e) or active(f):
                p=ratio(e)/ratio(f)
                a=max(a,p,1/p)
    for e,f,g in product(*graph):
        if active(e) or active(f) or active(g):
            p=ratio(e)*ratio(f)*ratio(g)
            a=max(a,p,1/p)
    return a
def pair(net):
    while True:
        n=rng.randint(4,7)
        js=[rng.randint(-19,19) for _ in range(n-1)]
        js.append(net-sum(js))
        g=[]
        active_n=rng.randint(0,n)
        for i,j in enumerate(js):
            k=Q(rng.randint(1,40))
            g.append([k+max(j,0),k+max(-j,0)]+[Q(rng.randint(-3,3)) if i<active_n else Q(0) for _ in (0,1)])
        if len(set(map(ratio,g)))==n:return g
def compression():
    # Includes an aggregate coinciding with the retained ratio 2.
    g=[[Q(x) for x in e] for e in [(12,6,2,1),(2,5,-1,1),(1,1,0,0),(3,1,0,0)]]
    assert stats(g)==stats(compress(g)) and len(compress(g))==2
    for _ in range(1200):
        net=rng.randint(-20,20)
        G=[pair(net) for _ in range(3)]
        H=list(map(compress,G))
        for g,h in zip(G,H):
            assert stats(g)==stats(h) and len(set(map(ratio,h)))==len(h)<=3
        assert cap(H)<=cap(G)
    print('exact compression: 1200 balanced graphs + coincident ratio fixture')
def attack():
    # Gross B->A total 1, three pairs, two independent channels per pair.
    count=0;gap=100;norm=100;rat=0
    for _ in range(20000):
        k=10**rng.uniform(-6,-1.85)
        v,a,b=[k*rng.uniform(.01,1) for _ in range(3)]
        A,B=1+a,1+b
        G=[]
        for i,(f,r) in enumerate([(1,v),(A-v,a),(B-v,b)]):
            u=f*k*rng.random()
            w=r*rng.random()
            G.append([[f-u,r-w,0.,0.],[u,w,0.,0.]])
        for g in G:
            for e in g:
                e[2],e[3]=[k*rng.uniform(-1,1) if rng.random()<.68 else 0. for _ in (0,1)]
        G[0][0][2]=0
        G[0][0][2]=2-sum(abs(e[i]) for g in G for e in g for i in (2,3))
        J=[[ -A,1.],[v,-B]]
        for g,(sa,sb) in zip(G,[(1,-1),(-1,0),(0,1)]):
            for e in g:
                for j in (0,1):
                    J[0][j]+=sa*current(e)*e[j+2]
                    J[1][j]+=sb*current(e)*e[j+2]
        p,c=J[0][0]/A,J[0][1]/A
        n,q=-J[1][0]/B,-J[1][1]/B
        d=c*n/q-p
        assert d>0 and p>0 and q>0 and J[0][0]+J[1][1]<0
        x=p/(1+sqrt(1+p/d))
        z=p-2*x
        R=q/z
        F=log(cap(G))
        h=1-p
        assert x<ceiling(R) and 2*tanh(F/4)>=capped(x,R)[2]-1e-12
        # B10 tested at the contact z, stronger than testing the minimum.
        loss=min(2*x,1/(2*expm1(F)))
        g=2*tanh(F/4)-1-2*x-z-max(0,x*x-(1-loss)*z)/max(z,(x+z)**2)
        tau=tanh(F/4)
        loss2=min(2*x,(1-tau)/2-(1-tau*tau)/(16*(1+2*x)))
        assert 2*tau>=1+2*x+x*x/(1-loss2)-1e-12
        assert g>=-1e-11
        gap=min(gap,g)
        if x<.41:continue
        count+=1
        r=1-max(abs(current(e)) for e in G[0] if e[2])
        y=min(v,r+.026*(v-r))
        rat=max(rat,R)
        P=2*(1-y)/A-1
        t=sum(abs(e[3]) for g in G for e in g)
        u=sum(abs(e[2]) for e in G[1]+G[2])
        D=(P-2*x)*((2-3*y)/(A*B)-P)-x*x
        assert D>=.05*(t+u+v-y)-1e-12
        B1=(2-3*y)/(A*(P+x*x/(P-2*x)))
        assert B1>=B-1e-12
        F1=log((A-y)*(B1-y)/(a*(B1-1)*y))
        norm=min(norm,F-F1)
        assert F1<=F+1e-10
    print('20000 order-two cases, min B10 pointwise slack',gap)
    print('near edge',count,'min cost improvement',norm,'largest original ratio',rat)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    compression()
    attack()
