
import pickle, numpy as np, json
from mpmath import mp, mpf, matrix, lu_solve, exp, log, sinh, sqrt, sech
mp.dps=50
keep=pickle.load(open('amp_near.pkl','rb'))  # made by our own earlier run
e,p,x,y,A,F=keep[0]
names=['DA','DB','kA','kB','X','Y','g1','g2','r1','r2','M']; P=[mpf(float(v)) for v in p]; DA,DB,kA,kB,X,Y,g1,g2,r1,r2,M=P; M=int(M); n=60
print(dict(zip(names,map(float,p))),e,A,F)
x=[mpf(float(v)) for v in x]; y=[mpf(float(v)) for v in y]
lap=lambda u,i:(( u[i-1]-u[i] if i>0 else 0)+(u[i+1]-u[i] if i<n-1 else 0))*n*n
def G(x,y):
    g=[]
    for i in range(n):
        S=g1*(y[i]-r1*x[i])+g2*x[i]**M*(y[i]-r2*x[i]); g.append((DA*lap(x,i)+kA*(X-x[i])+S,DB*lap(y,i)+kB*(Y-y[i])-S))
    return matrix([a for a,b in g]+[b for a,b in g])
for it in range(5):
    r=G(x,y); J=matrix(2*n,2*n)
    for i in range(n):
        for j,c in ((i-1,1),(i+1,1)):
            if 0<=j<n:
                J[i,j]+=DA*n*n; J[i,i]-=DA*n*n; J[n+i,n+j]+=DB*n*n; J[n+i,n+i]-=DB*n*n
        Sx=-g1*r1+g2*(M*x[i]**(M-1)*y[i]-(M+1)*r2*x[i]**M); Sy=g1+g2*x[i]**M
        J[i,i]+=Sx-kA; J[i,n+i]+=Sy; J[n+i,i]-=Sx; J[n+i,n+i]-=Sy+kB
    d=lu_solve(J,-r); x=[x[i]+d[i] for i in range(n)]; y=[y[i]+d[n+i] for i in range(n)]
    print(it,mp.nstr(max(abs(v) for v in r),5),mp.nstr(max(abs(v) for v in d),5))
Lam=log(max(x)/min(x)); 
ratios=[r1/r2, r2/r1]; loops=[abs(log(r1/r2)),abs(log(Y/X/r2))]  # conv-conv, catalysed conv-exchange
Fc=max(loops); Fmin=2*log(sinh((M+1)*Lam/4)/sinh((M-1)*Lam/4))
print('Lambda',mp.nstr(Lam,15),'Fc',mp.nstr(Fc,15),'bound',mp.nstr(Fmin,15),'min activity',mp.nstr(min(x+y),6),'smallest singular value',np.linalg.svd(np.array(J.tolist(),float),compute_uv=False)[-1],'residual',mp.nstr(max(abs(v) for v in G(x,y)),3))
al,be=kA/DA,kB/DB; print('alpha,beta',mp.nstr(al,6),mp.nstr(be,6),'(alpha-beta)C',mp.nstr((al-be)*(1-sech(sqrt(be)/2))/be,6),'extrema',sum((x[i]-x[i-1])*(x[i+1]-x[i])<0 for i in range(1,n-1)))
json.dump(dict(description='Stationary state of 60 diffusively coupled compartments, domain length 1, that violates the contrast bound. Equations for i=0..59, with L the second difference divided by (1/60)^2 and no flux at both ends: DA*L x + kA(X-x) + S = 0, DB*L y + kB(Y-y) - S = 0, S = g1(y-r1 x) + g2 x^M (y-r2 x). Parameters are the exact doubles printed with 17 digits.',
 parameters={k:repr(float(v)) for k,v in zip(names,p)},x=[mp.nstr(v,40) for v in x],y=[mp.nstr(v,40) for v in y],Lambda=mp.nstr(Lam,30),Fc=mp.nstr(Fc,30),bound=mp.nstr(Fmin,30)),open('discrete_counterexample.json','w'),indent=1)
print([mp.nstr(v,4) for v in x][:60])

