"""Threshold sensitivity if a measured ratio sets an illustrative transport cap."""
import csv,sys
from math import sqrt
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import product
def classify(r):
    assert r>1
    if r*r-4*r+1<0:return 'parallel'
    if r*r-6*r+1<0:return 'triangle'
    return 'saturated'
def run(dest):
    rows=[]
    for A,a,sa in [('Squint',32,5),('Cyclops',7,2)]:
        for B,b,sb in [('Lefty1',111,6),('Lefty2',189,30)]:
            C=Counter()
            for i,j in [(0,0),*product([-1,1],repeat=2)]:
                r=Q(b+j*sb,a+i*sa)
                mode=classify(r)
                if i:C[mode]+=1
                rows.append([A,B,i,j,str(r),mode,(2+sqrt(3))/float(r),(3+2*sqrt(2))/float(r)])
            print(A,B,classify(Q(b,a)),dict(C))
    assert Counter(s[5] for s in rows if s[2])==Counter(parallel=2,triangle=3,saturated=11)
    with (dest/'thresholds.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('A B shiftA shiftB illustrative_equal_time_cap regime tauB_over_tauA_split tauB_over_tauA_saturation'.split())
        w.writerows(rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(Path(sys.argv[1]))
