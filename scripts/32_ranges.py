"""Corner sensitivity tests for the effective diffusivities reported by Muller et al.,
Science 336, 721 (2012). Independent corners are stress cases only."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import csv,sys
from bulk import ceiling
from importlib import import_module
construct=import_module('30_bulk').construct
def run(dest):
    rows=[]
    for A,DA,SA in [('Squint',32,5),('Cyclops',7,2)]:
        for B,DB,SB in [('Lefty1',111,6),('Lefty2',189,30)]:
            x=Q(1,10); z=Q(DA,DB)
            e,m,p,n,s,y,F=construct(x,z)
            for i,j in product([-1,1],repeat=2):
                r=Q(DB+j*SB,DA+i*SA)
                assert 2<r<60
                # Hold the central kinetic Jacobian fixed. Minimize determinant
                # over all squared wave numbers in units of D_A/turnover.
                lin=1-p*r
                f=s*n-p-min(lin,0)**2/(4*r)
                assert f and (f<0)==(r>1/z)
                # Separately retune the kinetics to restore the same x.
                w=construct(x,1/r)
                rows.append([A,B,i,j,float(r),float(f),int(f<0),w[-1],ceiling(float(r))])
    with (dest/'corners.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['A','B','A_offset','B_offset','ratio','det_min','fixed_unstable','retuned_F','cap_ceiling'])
        w.writerows(rows)
    print(len(rows),'corners','ratio range',min(v[4] for v in rows),max(v[4] for v in rows),
          'fixed unstable',sum(v[6] for v in rows),'retuned F range',min(v[7] for v in rows),max(v[7] for v in rows))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(Path(sys.argv[1]))
