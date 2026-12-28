import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
q1,p1,q2,p2,X,Y,kA,dA,dB,LL=2.07057,2.98477,1.,.0857998,4.19453,1.,1e-6,.01,1e-4,24.92
def solve(c,x0=None,free='kB',kB=.1035,n=6000,xc=2.7):
    # faces clustered at front and at both walls
    g=lambda s:1/.004*np.exp(-abs(s-c)/.5)+1/.01+0*s
    s=np.linspace(0,LL,200001);G=np.r_[0,np.cumsum((g(s[1:])+g(s[:-1]))/2*np.diff(s))];n=int(G[-1]*1.5);f=np.interp(np.linspace(0,G[-1],n+1),G,s)
    h=np.diff(f);m=(f[1:]+f[:-1])/2;w=1/np.diff(m)
    L=sp.diags(1/h)@sp.diags([w,-(np.r_[w,0]+np.r_[0,w]),w],[-1,0,1]);j=np.searchsorted(m,c)
    rt=np.sort(np.roots([-p2,q2*Y,-p1,q1*Y]).real)
    if x0 is None: x=rt[2]+(rt[0]-rt[2])*(1+np.tanh((m-c)/.1))/2
    else: x=np.interp(m,x0[0],x0[1])
    y=(kB*Y+(p1+p2*x*x)*x)/(kB+q1+q2*x*x) if x0 is None else np.interp(m,x0[0],x0[2])
    pin=x[j] if x0 is None else xc
    pin=xc
    for it in range(200):
        R=q1*y-p1*x+x*x*(q2*y-p2*x);Rx=-p1+2*x*q2*y-3*p2*x*x;Ry=q1+q2*x*x
        GG=np.r_[dA*(L@x)+R+kA*(X-x),dB*(L@y)-R+kB*(Y-y),x[j]-pin]
        e=sp.csr_matrix(([1.],([0],[j])),(1,n))
        J=sp.bmat([[dA*L+sp.diags(Rx-kA),sp.diags(Ry),None],[sp.diags(-Rx),dB*L-sp.diags(Ry+kB),sp.csr_matrix((Y-y)[:,None])],[e,None,sp.csr_matrix((1,1))]],format='csc')
        d=sl.spsolve(J,-GG);t=min(1,.3/abs(d[:n]/x).max(),.3/abs(d[n:-1]/y).max());x=x+t*d[:n];y=y+t*d[n:-1];kB+=t*d[-1]
        if abs(d).max()<1e-10:break
    return m,x,y,kB,it,abs(GG).max(),(np.diff(x)<=1e-9).all()
for c in (9.,9.5,10,10.3,10.6,11,11.5,12,12.46,12.8,13,14):
    m,x,y,kB,it,res,mono=solve(c)
    # an independent start can also end at a uniform state or at a negative exchange constant: these are not front solutions
    if res<1e-8 and mono and kB>0 and np.log(x.max()/x.min())>.5:print(c,'kB %.7f'%kB,'Lambda %.5f'%np.log(x.max()/x.min()),len(m),'%.4f'%abs(np.diff(np.log(x))).max(),flush=True)
