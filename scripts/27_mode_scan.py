"""Independent screen for a missed earlier mode. For each sampled drive value
minimize det(J-KD) on K=(pi*j)^2 without a cutoff on j. Trace is largest at j=0.
Do not interpret a finite drive mesh as a proof of the first crossing."""
import numpy as np,json,csv
from pathlib import Path
data=Path(__file__).resolve().parent.parent/'data'
rows=list(csv.DictReader((data/'branches_first_mode.csv').open()))
pars=json.loads((data/'branch_parameters.json').read_text())
mesh=3200
def run(g):
    rr=sorted([r for r in rows if int(r['exchanged_both'])==g],key=lambda r:int(r['record']))
    p=pars[('one','two')[g]]
    assert len(p)==len(rr)
    A,B=np.array([q[:2] for q in p]).T
    if g:
        a,b,c,d=np.array([q[2] for q in p]).T
        L=np.array([q[3] for q in p])
        fc=np.maximum(1,abs(1+L))
    else:
        a,X=np.array([q[2:] for q in p]).T;b=0.;fc=1.
    t=np.array([float(r['Fc_first_onset']) for r in rr])/fc
    mode=np.array([int(r['first_mode']) for r in rr])
    x=y=np.ones_like(t)
    maxj=0
    for step in np.r_[np.arange(mesh)/mesh,1-1e-8,1+1e-8]:
        T=t*step
        if g:
            u=np.exp(L*T/2);v=np.exp(T/2)
            ky=b/u;P=Q=c;G=d*v;H=d/v
            for it in range(25):
                sy=Q+G*x*x;sx=2*G*x*y-P-3*H*x*x
                f=sy*y-x*(P+H*x*x)
                r=a*(1-x)+f;s=b*u-ky*y-f
                det=a*(sy+ky)-ky*sx
                dx=((sy+ky)*r+sy*s)/det;dy=((a-sx)*s-sx*r)/det
                if np.max(abs(dx)/x+abs(dy)/y)<2e-9:break
                x=x+dx;y=y+dy
                assert np.all((x>0)&(y>0))
            else:raise ArithmeticError('uniform state did not converge')
        else:
            ky=0.;x=X;G=np.exp(T);sy=1+G*x*x;y=x*(1+x*x)/sy
            sx=2*G*x*y-1-3*x*x
        tr=sx-a-sy-ky
        lin=A*(sy+ky)+B*(a-sx);const=a*(sy+ky)-ky*sx
        j=np.floor(np.sqrt(np.maximum(0.,-lin/(2*A*B)))/np.pi).astype(int)
        def val(j):
            k=(j*np.pi)**2
            return const+k*(lin+k*(A*B))
        l=val(j);r=val(j+1)
        pick=j+(r<l)
        maxj=max(maxj,pick.max())
        bad=(np.minimum(l,r)<=0)|(tr>=0)
        if step<1: assert not bad.any(),(g,step,np.where(bad)[0])
        else:
            assert bad.all(),(g,np.where(~bad)[0])
            assert np.all(np.where(tr>=0,0,pick)==mode),(g,np.where(np.where(tr>=0,0,pick)!=mode)[0])
            assert np.all((mode==0)==(tr>=0))
            assert np.all(const[mode==0]>0)
    print('both exchanged',g,'cases',len(t),'mesh',mesh,'largest minimizing index',maxj,'mismatches 0')
if __name__=='__main__':
    for g in [0,1]:run(g)
