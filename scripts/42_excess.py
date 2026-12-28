"""High-precision approach to the raw order threshold at fixed x and R."""
from pathlib import Path
import csv,sys
import mpmath as mp
mp.mp.dps=90
D=mp.mpf
def parameters(x,R):
    a=x*x
    if x+a<=1: zstar=a
    elif a>=1+2*x:zstar=D(0)
    else:zstar=mp.findroot(lambda z:(x+z)**3+z-x-2*x*x,(0,1))
    z=max(zstar,min(1/R,(1+mp.sqrt(1+4*R*(1+x)))/(2*R)-x))
    P=1+2*x+z
    g=(x+z)**2/z
    Q=min(1,R*z,P/g)
    assert z>0 and Q>z
    B=P+1-Q
    if z>a+D('1e-65'):
        c=a/z
        V=max(D(0),1-2*c); K=4*P*P*(1+g*(1-V)**2/(P-V-g))
        return 'parallel' if V else 'return',z,B,K,V,None,None
    qp=(x+2*a-z)/(x+z)**3
    if abs(z-a)<D('1e-65') and x+a<=1:
        l=1/qp;mode='unit'
    elif abs(qp-1)<D('1e-65'):l=1;mode='interior'
    else:l=(R-1)/(R-qp);mode='capped'
    b=l*Q+1-Q; c=B+l/g
    return mode,z,B,27*P*b*c,P,b,c

def one(xs,rs,m):
    x=D(xs);R=D(rs)
    mode,z0,M0,K,U,b,c=parameters(x,R)
    h=D(10)**(-m)
    if mode in ['return','parallel']:
        z=z0;P=M0;g=(x+z)**2/z;B0=(P-U)/g
        T=U+(1-U)*(B0-U)/(B0-1)
        r=h;d=r*U/T;alpha=r-d
        V=r+U;A=D(1);a=1-alpha
        M=P/(1-2*r)
        B=a*(P-V)/g
        q=D(1);n=(P-V)/B
        rates=[(a-d)*(1-V)*(B-V)/(r*alpha*(B-a))]
        if d:rates.append((a-d)*U/(r*d))
        E=max(rates);power=2
        assert B>a and min(rates)>1 and abs(M*(a-d-r)-P)<D('1e-70')
    else:
        alpha=h/(3*U);beta=h/(3*b);r=h/(3*c)
        A=1+alpha;B=1+beta
        Q=lambda z:(1+2*x+z-r/A)*z/(B*(x+z)**2)
        if mode=='unit':z=mp.findroot(lambda t:Q(t)-1,z0)
        elif mode=='capped':z=mp.findroot(lambda t:Q(t)-R*t,z0)
        else:z=z0
        q=Q(z);P=1+2*x+z
        n=(P*A-r)/B;a=1/A
        M=(P*A+(1-q)*B)/(1-r)
        E=(A-r)*(B-r)/(alpha*beta*r);power=3
        assert 0<r<1 and A>1 and B>1
    y=q/z;p=2*x+z
    assert y>1 and y<R+D('1e-60') and q<=1+D('1e-60')
    assert abs(a*n-y*(x+z)**2)<D('1e-63') and abs(q-y*(p-2*x))<D('1e-63')
    assert p>x and q>0 and M>M0
    rel=abs((M-M0)**power*E/K-1)
    return [xs,rs,mode,m,power,*[mp.nstr(i,26) for i in (M0,M-M0,K,E,y,z,q,rel)]]
def run(dest):
    trials=[('.10','2'),('.2','10'),('.4','5'),('.48','3'),('.1','100'),('.4','6.25'),('.5','10'),('.6','4'),('.7','1.5'),('.7','2.5'),('1','1.1'),('1','10'),('1.4','1.6'),('1.4','100'),('2','1.5'),('2.3','15')]
    result=[]
    for x,R in trials:
        rows=[one(x,R,m) for m in (4,6,8,12,18,24)]
        result.extend(rows)
        print(x,R,rows[-1][2],rows[-1][-1])
        assert D(rows[-1][-1])<D('1e-19')
    with (dest/'excess.csv').open('w',newline='') as f:
        w=csv.writer(f); w.writerow('x R mode step power M0 excess constant E ratio z q error'.split());w.writerows(result)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(Path(sys.argv[1]))
