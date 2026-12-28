# Existence proof for the stationary state of 60 compartments (Sec. S7): contraction of a simplified Newton map in exact rational arithmetic.
# The parameters are the exact binary values of the stored double-precision numbers.
import json,os,sys,time
from fractions import Fraction as Fr
import numpy as np
def ok(c,what):
    if not c: raise SystemExit('FAILED: '+what)
d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','discrete_counterexample.json'))); n=60; P=d['parameters']
par={k:Fr(float(v)) for k,v in P.items()}; DA,DB,kA,kB,X,Y,g1,g2,r1,r2=[par[k] for k in 'DA DB kA kB X Y g1 g2 r1 r2'.split()]; ok(float(P['M'])==3,'order')
x=[Fr(v) for v in d['x']]; y=[Fr(v) for v in d['y']]; h2=n*n; N=2*n
def f():
    o=[]
    for i in range(n):
        l=lambda u:((u[i-1]-u[i]) if i else 0)+((u[i+1]-u[i]) if i<n-1 else 0)
        S=g1*(y[i]-r1*x[i])+g2*x[i]**3*(y[i]-r2*x[i]); o.append((DA*h2*l(x)+kA*(X-x[i])+S,DB*h2*l(y)+kB*(Y-y[i])-S))
    return [a for a,_ in o]+[b for _,b in o]
rows=[{} for _ in range(N)]
def add(i,j,v): rows[i][j]=rows[i].get(j,0)+v
for i in range(n):
    for j in (i-1,i+1):
        if 0<=j<n: add(i,j,DA*h2); add(i,i,-DA*h2); add(n+i,n+j,DB*h2); add(n+i,n+i,-DB*h2)
    Sx=-g1*r1+g2*(3*x[i]**2*y[i]-4*r2*x[i]**3); Sy=g1+g2*x[i]**3
    add(i,i,Sx-kA); add(i,n+i,Sy); add(n+i,i,-Sx); add(n+i,n+i,-Sy-kB)
J=np.array([[float(rows[i].get(j,0)) for j in range(N)] for i in range(N)]); Bf=np.linalg.inv(J); B=[[Fr(round(v*2**60),2**60) for v in r] for r in Bf]
F=f(); r=Fr(1,10**20)
BF=max(abs(sum(b*a for b,a in zip(row,F))) for row in B)
q0=Fr(0); nB=Fr(0)
for i in range(N):
    acc=[Fr(0)]*N
    for k in range(N):
        b=B[i][k]
        if b:
            for j,v in rows[k].items(): acc[j]+=b*v
    acc[i]-=1; q0=max(q0,sum(map(abs,acc))); nB=max(nB,sum(map(abs,B[i])))
xm=max(x)+r; ym=max(y)+r
# Lipschitz constant of J in the max norm: second derivatives S_xx=g2(6xy-12 r2 x^2), S_xy=3 g2 x^2
Lc=2*(0)+ (g2*(6*xm*ym+12*r2*xm**2)+2*3*g2*xm**2)
q=q0+nB*Lc*r
print('residual %.2e |B f| %.2e q0 %.2e q %.2e contraction'%(max(map(abs,F)),BF,q0,q), q<1 and BF+q*r<r, 'positive',min(x+y)>r)
Q=(max(x)-r)/(min(x)+r); ok(par['r1']>par['r2'],'order of the ratios')
R=r1/r2; R2=Y/(X*r2); R3=max(R,1/R,R2,1/R2) # e^Fc
need=Q+2+1/Q   # M=3: sinh(L)/sinh(L/2) squared = 4cosh^2(L/2)
print('e^Fc %.6f  required >= %.6f'%(R3,need),'violated',R3<need,'Lambda>Fc',Q>R3)
s=[x[i+1]-x[i] for i in range(n-1)]; ok(all(abs(v)>2*r for v in s),'separation of neighboring values'); print('interior extrema',sum(a*b<0 for a,b in zip(s,s[1:])))
ok(q<1 and BF+q*r<r,'contraction'); ok(min(x+y)>r,'positivity'); ok(R3<need and Q>R3,'violation of the bound'); ok(sum(a*b<0 for a,b in zip(s,s[1:]))==6,'extrema'); print('all checks passed')
