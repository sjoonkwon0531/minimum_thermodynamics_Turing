"""Elementary finite-field check of the cycle types used in the octic proof.
No computer algebra system, polynomial factorization library or group oracle.
"""
from pathlib import Path
import csv,sys
def trim(v,p):
    v=[x%p for x in v]
    while v and not v[-1]:v.pop()
    return v
def remainder(a,b,p):
    a=trim(a,p)
    while len(a)>=len(b):
        c=a[-1]*pow(b[-1],-1,p)%p
        for i,j in enumerate(b):a[len(a)-len(b)+i]-=c*j
        a=trim(a,p)
    return a
def gcddegree(a,b,p):
    while b:a,b=b,remainder(a,b,p)
    return len(a)-1
def mult(a,b,p,q):
    v=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return remainder(v,q,p)
def test(h,p):
    q=trim(h,p)
    assert len(q)==9 and gcddegree(q,trim([i*q[i] for i in range(1,9)],p),p)==0
    v=[0,1]; deg=[]; counts={}
    for k in range(1,9):
        out=[1]
        for _ in range(p):out=mult(out,v,p,q)
        v=out
        w=v+[0,0];w[1]-=1
        t=gcddegree(q,trim(w,p),p);deg.append(t)
        m=t-sum(j*counts[j] for j in counts if k%j==0)
        assert m>=0 and m%k==0
        counts[k]=m//k
    pat=[k for k in counts for _ in range(counts[k])]
    print('p',p,'gcd degrees',deg,'irreducible degrees',pat)
    assert sum(pat)==8
    return pat
def main(d):
    with (d/'octic.csv').open() as f:q=[int(r['Q']) for r in csv.DictReader(f)]
    assert test(q,7)==[8]
    assert test(q,17)==[1,2,5]
    assert test(q,41)==[1,7]
    # An independent rational bracket using Horner evaluation homogenized to integers.
    a=244071166953326723436113999414415962696604296853811
    D=10**49
    def val(w):return sum(c*w**i*D**(8-i) for i,c in enumerate(q))
    assert val(a)<0<val(a+1)
    print('integer signs verified, D=10^49')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    main(Path(sys.argv[1]))
