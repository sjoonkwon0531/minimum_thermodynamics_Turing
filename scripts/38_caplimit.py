"""Rational stationary witnesses for B15 including a passive parallel path."""
from fractions import Fraction as Q
import csv,sys
from pathlib import Path
def make(R,bits):
    z=1/R
    G=(1+z)**2/(4*z)
    assert 1<G<2
    V0=max(Q(0),3-2*G)
    B0=(2-V0)/G
    T=V0+(1-V0)*(B0-V0)/(B0-1)
    C=16*(2*G-1)**2 if V0 else 32/(2-G)
    assert C==16*T
    delta=(1-z)*(G-1)*(2-G)*Q(1,2**bits)
    x=(1-z-delta)/2
    r=delta/4
    D=r*V0/T
    alpha=r-D
    b=1-alpha
    V=V0+r
    B=b*(2-delta-V)/(1-delta+x*x/z)
    a1=(b-D,r); a2=(D,V0); a3=(1-V,alpha); a4=(B-V,B-b)
    assert min(*a1,*a3,*a4)>0 and (min(*a2)>0 if V0 else a2==(0,0))
    assert a1[0]+a2[0]+a3[1]==a1[1]+a2[1]+a3[0]==1
    assert a1[1]+a2[1]+a4[0]==a1[0]+a2[0]+a4[1]==B
    J=2*(a1[0]-a1[1])-1
    n=2*(a1[0]-a1[1])-V
    assert J==1-delta and J-B<0 and J>x>0
    assert b*n-J*B==B*x*x/z and J*B*x/z-x*B==2*B*x*x/z
    rates=[a1[0]*a3[0]*a4[0]/(a1[1]*a3[1]*a4[1])]
    if V0:rates.append(a1[0]*a2[1]/(a1[1]*a2[0]))
    assert min(rates)>1
    obs=delta**2*max(rates)
    return [str(R),bits,str(delta),str(x),len(rates)+2,str(C),float(obs),float(abs(obs/C-1))]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    rows=[]
    for rs in ['1.02','1.2','1.5','2','3','3.46875','3.732','3.733','4','5','5.8','5.8284']:
        for j in [6,10,14,20,30,40]:
            rows.append(make(Q(rs),j))
    print(len(rows),'contacts, largest final relative error',max(r[-1] for r in rows if r[1]==40))
    assert max(r[-1] for r in rows if r[1]==40)<1e-9
    with (Path(sys.argv[1])/'caplimit.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('cap bits delta chi channels coefficient expF_delta2 rel_error'.split())
        w.writerows(rows)
