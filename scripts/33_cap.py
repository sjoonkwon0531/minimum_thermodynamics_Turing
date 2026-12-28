"""Independent grid envelope check and finite onsets at the analytical cap optimum."""
import numpy as np
from bulk import capped
from pathlib import Path
import csv,sys
def check(dest):
    grid=np.linspace(0.,1.,20001); rows=[];counts=[0,0]
    for x in [.01,.05,.1,.2,.4,.6,.7,.8,1.,1.2,1.5,2.,2.4,2.42,4.]:
        for R in [1.,1.01,1.3,1.5,2.,3.,4.,5.,6.,10.,20.,30.,50.,60.,100.,1000.]:
            z,Q,B=capped(x,R)
            V=2+2*x+grid-np.minimum(1,np.minimum(R*grid,grid*(1+2*x+grid)/(x+grid)**2))
            assert B<=min(V)+1e-11
            if B>=2+2*x-1e-13:
                counts[0]+=1
                u=1e-7;l=8*x/u
                C=np.array([[x+u,u/l],[-u*l,x-u]])
                D=x*np.eye(2); H=np.array([[1,.5],[.5,1]])
                S=2+2*x+2*u;ratio=1.
            else:
                counts[1]+=1
                assert 0<z<Q
                q=Q-1e-6*(Q-z)
                P=1+2*x+z
                e=min(1e-8,(z*P-q*(x+z)**2)/(2*z*(P+1)))
                assert e>0
                n=q*(x+z)**2/(z*(1-e));w=1-2*e
                m=(n+e)/w; inhib=(P-n-e)/w; mb=(1-q)/w
                assert min(m,inhib,mb)>0
                C=np.array([[w*(m+inhib)-1,1-e],[e-m*w,mb*w-1]])
                ratio=q/z
                D=np.diag([x,x*ratio]);H=np.diag([q/(2*(P-1)),1.])
                S=(m+inhib+mb)*np.tanh(.75*np.log((1-e)/e))
            assert np.trace(C@H)<0 and 1-1e-12<=ratio<=R+1e-12
            assert -1e-11<S-B<2e-6
            for k in (0,.5,1,1.25,4):
                assert abs(np.linalg.det(C-k*D)-np.linalg.det(D)*(k-1)**2)<1e-8
            rows.append([x,R,z,Q,B,ratio,S,S-B,min(V)-B])
    print('closed form checks',len(rows),'exchange and triangle',counts,'largest witness gap',max(r[7] for r in rows))
    with (dest/'capped.csv').open('w',newline='') as h:
        w=csv.writer(h); w.writerow('chi cap z Q optimum ratio realized gap grid_gap'.split());w.writerows(rows)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    check(Path(sys.argv[1]))
