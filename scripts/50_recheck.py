"""Sensitivity of the exact cover to partition, arithmetic precision and order.
The outer inequalities are shared; this is a repeat audit, not a second proof.
"""
from importlib import import_module
from fractions import Fraction as F
def repeat():
    m=import_module('48_global')
    D=m.D=10**15
    m.HHI*=1000;m.HLO*=1000
    stack=[(6*D//1000,14*D//100,0,D,0,D)]
    n=q=0
    while stack:
        box=stack.pop();n+=1
        code=m.reject(m.HHI,box)
        if code:
            q+=int(code==2)
            continue
        i=max((4,2,0),key=lambda i:(box[i+1]-box[i])*[5,1,1][i//2])
        mid=(box[i]+box[i+1])//2
        assert box[i]<mid<box[i+1]
        stack.extend([box[:i]+(mid,)+box[i+1:],box[:i+1]+(mid,)+box[i+2:]])
    print('wider domain, units 1e-15, changed splitting, boxes',n,'projected leaves',q)
def control():
    h=F('4.940356');E=h*h
    z,b,V=map(F,['.06911897517297','.91627692758675','.73930800049811'])
    P=F('1.2')+z;g=(F('.1')+z)**2/z;L=b*(P-V)/g
    sigma=(1-V)*(L-V)/((1-b)*(L-b))
    G=(E-sigma)*(b-V/sigma)/(E-1)
    assert G>P/2
    D=10**12
    box=tuple(k for t in [z,b,V] for k in [int(t*D),int(t*D)+1])
    m=import_module('48_global')
    assert m.reject(m.HHI,box)==2
    print('positive control retained for projection, G-P/2 > 0 at upper cap')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    control()
    repeat()
