"""Test of the two-point estimate in Proposition 3: for -div grad W+beta W=u with impermeable walls, |W(Q)-W(P)|<=C(|Q-P|)*(max u-min u).
For a given pair of points the largest possible difference is the integral of the positive part of G(Q,.)-G(P,.) (G: Green function), which is computed
here for every pair of cells of a rectangle, so that no choice of u is needed."""
import numpy as np
def ratio(Lx,Ly,nx,ny,beta):
    def one(L,n):
        k=np.arange(n); s=(k+.5)/n; V=np.sqrt(2/n)*np.cos(np.pi*np.outer(s,k)); V[:,0]=np.sqrt(1/n); return s*L,V,4*(n/L)**2*np.sin(np.pi*k/2/n)**2
    sx,Vx,lx=one(Lx,nx); sy,Vy,ly=one(Ly,ny); V=np.kron(Vx,Vy); lam=np.add.outer(lx,ly).ravel()+beta
    inv=np.where(lam>1e-12,1/np.where(lam>1e-12,lam,1),0.); G=(V*inv)@V.T; P=np.array([(a,b) for a in sx for b in sy]); L=np.hypot(Lx,Ly); best=0
    for i in range(len(P)):
        d=np.maximum(G-G[i],0).sum(1); r=np.hypot(*(P-P[i]).T); q=np.sqrt(beta)
        C=r*(2*L-r)/8 if beta==0 else (1-np.cosh(q*(L-r)/2)/np.cosh(q*L/2))/beta
        k=r>0; best=max(best,(d[k]/C[k]).max())
    return best
print('largest ratio of the two sides; the excess above 1 on an interval is a grid error, which halves with the cell size')
for b in (0,1,10,100):
    print('beta=%g'%b,' interval, 50 to 400 cells:',' '.join('%.4f'%ratio(1,1e-3,n,1,b) for n in (50,100,200,400)),' square, 10 to 40 cells per side:',' '.join('%.4f'%ratio(1,1,n,n,b) for n in (10,20,40)),
          ' rectangle 1 x 0.2, 50x10 and 100x20 cells:',' '.join('%.4f'%ratio(1,.2,5*n,n,b) for n in (10,20)))
