
import os
os.environ['OPENBLAS_NUM_THREADS']='1'; os.environ['OMP_NUM_THREADS']='1'
import numpy as np, warnings
warnings.filterwarnings('ignore'); np.seterr(all='ignore')
"""Stationary patterns of dA x''+kA(X-x)+S=0, dB y''+kB(Y-y)-S=0, S=q1 y-p1 x+x^2(q2 y-p2 x), impermeable ends.
Unknowns are ln x, ln y and the drive T. A branch starts at the FIRST neutral mode of the uniform state on the unit interval."""
def coef(p,T):
    """kA, kA X, kB, kB Y, q1, p1, q2, p2 and their derivatives with respect to T"""
    if p[0]=='one':
        _,DA,DB,e,X=p; r=np.exp(T); return np.array([e,e*X,0,0,1,1,r,1.]),np.array([0,0,0,0,0,0,r,0.])
    _,DA,DB,w,c=p; a,b=np.exp(c*T/2),np.exp(-c*T/2); f,g=np.exp(T/2),np.exp(-T/2)
    return np.array([w[0],w[0],w[1]*b,w[1]*a,w[2],w[2],w[3]*f,w[3]*g]),np.array([0,0,-c/2*w[1]*b,c/2*w[1]*a,0,0,w[3]*f/2,-w[3]*g/2])
def Fc(p,T):
    if p[0]=='one': return T
    return T*max(1.,abs(1+p[4]))   # loops catalysed-uncatalysed and catalysed-reservoir (A: activity 1, B: exp(cT))
def react(k,x,y):
    kA,kX,kB,kY,q1,p1,q2,p2=k; S=q1*y-p1*x+x*x*(q2*y-p2*x)
    Sx=-p1+2*x*q2*y-3*p2*x*x; Sy=q1+q2*x*x
    return kX-kA*x+S,kY-kB*y-S,Sx-kA,Sy,-Sx,-Sy-kB
def dT(kd,x,y):
    kA,kX,kB,kY,q1,p1,q2,p2=kd; S=q1*y-p1*x+x*x*(q2*y-p2*x); return kX-kA*x+S,kY-kB*y-S
def uniform(p,T,u):
    k,_=coef(p,T)
    if p[0]=='one':
        X=p[4]; return np.log(np.array([X,X*(1+X*X)/(1+np.exp(T)*X*X)]))
    for _ in range(60):
        x,y=np.exp(u); a,b,j11,j12,j21,j22=react(k,x,y); J=np.array([[j11*x,j12*y],[j21*x,j22*y]])
        try: d=np.linalg.solve(J,-np.array([a,b]))
        except np.linalg.LinAlgError: return None
        d=np.clip(d,-1,1); u=u+d
        if abs(d).max()<1e-12: return u
    return None
def uniform_from_zero(p,T,n=400):
    """uniform state that is connected to the one at zero drive"""
    u=np.zeros(2)
    for t in np.linspace(1e-6,T,n): u=uniform(p,t,u)
    return u
def modes(p,T,u,K,scale=1.):
    k,_=coef(p,T); x,y=np.exp(u); _,_,a,b,c,d=react(k,x,y); DA,DB=p[1]*scale,p[2]*scale
    return (a-DA*K)*(d-DB*K)-b*c,a+d-(DA+DB)*K
def first(p,K,Tmax,nT=800):
    """first zero of any det (stationary) or trace (oscillatory) as T rises from 0; mode 0 is the uniform mode"""
    u=np.zeros(2); prev=None
    for T in np.linspace(1e-6,Tmax,nT):
        v=uniform(p,T,u)
        if v is None: return None
        D,tr=modes(p,T,v,K); bad=(D[1:]<=0).any() or tr.max()>=0 or (D[0]<=0 if p[0]=='two' else False)
        if bad:
            if prev is None: return None
            a,b_=prev[0],T; ua=prev[1]
            for _ in range(60):
                m=(a+b_)/2; um=uniform(p,m,ua)
                if um is None: return None
                Dm,tm=modes(p,m,um,K); bd=(Dm[1:]<=0).any() or tm.max()>=0 or (Dm[0]<=0 if p[0]=='two' else False)
                if bd: b_=m; ub=um
                else: a=m; ua=um
            Dm,tm=modes(p,b_,ub,K); j=1+int(np.argmin(Dm[1:]/(abs(tm[1:])**2))); kind='stationary' if Dm[1:].min()<=0 else ('uniform' if Dm[0]<=0 else 'oscillatory')
            js=np.where(Dm[1:]<=0)[0]+1
            return b_,ub,(int(js[0]) if len(js) else 0),kind
        prev=(T,v); u=v
    return None
def cubic(p,T,u,K,scale=1.):
    """coefficient of the first harmonic in the cubic order of the amplitude expansion at the neutral mode K. If the uniform state loses
    stability as T increases, a positive value means that the branch starts toward smaller T (subcritical)."""
    k,_=coef(p,T); kA,_,kB,_,q1,p1,q2,p2=k; x,y=np.exp(u); DA,DB=p[1]*scale,p[2]*scale
    Sx=-p1+2*x*q2*y-3*p2*x*x; Sy=q1+q2*x*x; t=-(kA+DA*K)/(kB+DB*K); Q=q2*y-3*p2*x+2*q2*x*t; w=[]
    for L in (0.,4*K):
        A,B=kA+DA*L,kB+DB*L; D=-Sx*B+A*Sy+A*B; w.append(Q/(2*D)*np.array([B,-A]))
    a,b=w[0]+w[1]/2; Sxx=2*(q2*y-3*p2*x); Sxy=2*q2*x
    return Sxx*a+Sxy*(b+t*a)+.75*(q2*t-p2)
class Sys:
    def __init__(s,p,n,scale):
        s.p,s.n=p,n; L=np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)-2*np.eye(n); L[0,0]=L[-1,-1]=-1; s.L=L*n*n; s.DA,s.DB=p[1]*scale,p[2]*scale; s.I=np.arange(n)
    def ev(s,z):
        n=s.n; x,y=np.exp(z[:n]),np.exp(z[n:2*n]); k,kd=coef(s.p,z[-1]); a,b,j11,j12,j21,j22=react(k,x,y); g1,g2=dT(kd,x,y)
        G=np.r_[s.DA*(s.L@x)+a,s.DB*(s.L@y)+b]; M=np.zeros((2*n+1,2*n+1)); I=s.I
        M[:n,:n]=s.DA*s.L; M[I,I]+=j11; M[I,n+I]=j12; M[n:2*n,n:2*n]=s.DB*s.L; M[n+I,n+I]+=j22; M[n+I,I]=j21
        M[:-1,:-1]*=np.r_[x,y]; M[:-1,-1]=np.r_[g1,g2]
        sc=1/np.abs(M[:-1]).max(1); return G*sc,M,sc
    def corr(s,z0,t,ds,damp=False):
        w=np.r_[np.full(2*s.n,1/s.n),1.]; z=z0+ds*t
        for it in range(60 if damp else 10):
            G,M,sc=s.ev(z); M[:-1]*=sc[:,None]; M[-1]=w*t; r=np.r_[G,(w*t*(z-z0)).sum()-ds]
            try: d=np.linalg.solve(M,-r)
            except np.linalg.LinAlgError: return None
            m=abs(d).max()
            if not np.isfinite(m) or (m>2 and not damp): return None
            z=z+d*(min(1,.5/m) if damp else 1)
            if m<1e-10 or (m<1e-6 and abs(G).max()<1e-13):   # second case: residual at rounding level in an ill-conditioned state
                tn=np.linalg.solve(M,np.r_[np.zeros(2*s.n),1.]); return z,tn/np.sqrt((w*tn*tn).sum()),it
        return None
def bisect_fold(S,z,t,ds):
    """z,t with t[-1]<0 and a step ds after which t[-1]>0"""
    lo,hi=0.,ds; best=None
    for _ in range(45):
        m=(lo+hi)/2; r=S.corr(z,t,m) or S.corr(z,t,m,True)
        if r is None: return None
        best=r
        if r[1][-1]<0: lo=m
        else: hi=m
        if hi-lo<1e-9: break
    return best
def refine(S,zf,n):
    """locate the same fold on a grid twice as fine"""
    n2=2*n; s=(np.arange(n)+.5)/n; s2=(np.arange(n2)+.5)/n2; S2=Sys(S.p,n2,1.); S2.DA,S2.DB=S.DA,S.DB
    z=np.r_[np.interp(s2,s,zf[0][:n]),np.interp(s2,s,zf[0][n:2*n]),zf[0][-1]]; t=np.r_[np.interp(s2,s,zf[1][:n]),np.interp(s2,s,zf[1][n:2*n]),zf[1][-1]]
    r=S2.corr(z,t,0.,True)
    if r is None: return None
    if r[1]@t<0: r=(r[0],-r[1],0)
    ds=.01; z,t=r[0],r[1]
    if t[-1]>0: # go backwards first
        for _ in range(40):
            q=S2.corr(z,-t,ds)
            if q is None: return None
            q=(q[0],q[1] if q[1]@(-t)>0 else -q[1]); z,t=q[0],-q[1]
            if t[-1]<0: break
            ds*=1.5
        else: return None
    ds=.01
    for _ in range(40):
        q=S2.corr(z,t,ds)
        if q is None: return None
        tt=q[1] if q[1]@t>0 else -q[1]
        if tt[-1]>0: return bisect_fold(S2,z,t,ds)
        z,t=q[0],tt; ds*=1.5
    return None
def run(a):
    i,p,Tmax,n=a
    try: return i,work(p,Tmax,n)
    except Exception as e: return i,dict(status='error '+repr(e)[:80])
def work(p,Tmax,n,steps=600,ends=False,dsmax=.3,ds0=.01,cmin=.95):
    """follow one branch. Columns of path: drive T, contrast of x, largest increase of x between neighbors divided by its range (0: monotonic),
    ln y at the maximum minus ln y at the minimum of x, largest step of ln x, end-to-end difference of ln x, and with ends=True of x"""
    K=(np.pi*np.arange(0,200))**2; f=first(p,K,Tmax)
    if f is None: return dict(status='no instability')
    T0,u0,j,kind=f; out=dict(T_first=T0,mode=j,kind=kind)
    out['n']=n
    if kind!='stationary': out['status']='first instability '+kind; return out
    sc=float(j*j); S=Sys(p,n,sc)
    k2=4*n*n*np.sin(np.pi*np.arange(n)/2/n)**2     # grid modes of the interval 1/j
    ps=(p[0],p[1]*sc,p[2]*sc)+tuple(p[3:]); g=first(ps,k2,Tmax)
    if g is None or g[3]!='stationary' or g[2]!=1: out['status']='grid onset is not mode 1'; return out
    Ton,uo=g[0],g[1]; out['T_on']=Ton; out['C']=cubic(p,T0,u0,(np.pi*j)**2); sub=out['C']>0
    k3=16*n*n*np.sin(np.pi*np.arange(2*n)/4/n)**2; out['T_on_fine']=first(ps,k3,Tmax)[0]
    z=np.r_[np.full(n,uo[0]),np.full(n,uo[1]),Ton]
    G,M,s_=S.ev(z); phi=np.linalg.svd(M[:-1,:-1]*s_[:,None])[2][-1]; phi*=np.sign(phi[0]); w=np.r_[np.full(2*n,1/n),1.]; t=np.r_[phi,0.]; t/=np.sqrt((w*t*t).sum())
    ds=ds0; P=[]; folds=[]; end='steps'
    for k in range(steps):
        r=S.corr(z,t,ds)
        if r is not None:
            zn,tn,it=r; lam=zn[0]-zn[n-1]
            ch=zn-z; ch/=np.sqrt((w*ch*ch).sum())
            if lam<=1e-5 or tn@(w*t)<.3 or (ds>1e-3 and min(tn@(w*t),ch@(w*t),ch@(w*tn))<cmin): r=None      # a turn of more than about 18 degrees per step: shorten the step, the path could change the branch
            elif not P and sub and tn[-1]>=0 and ds>2e-4: r=None      # the expansion predicts a fold that this first step has passed
        if r is None:
            ds/=2
            if ds<1e-6: end='small step'; break
            continue
        if P and t[-1]<0 and tn[-1]>=0:
            b=bisect_fold(S,z,t,ds)
            if b is not None:
                bz=b[0]; f2=refine(S,b,n); sv=np.linalg.svd(S.ev(bz)[1][:-1,:-1]*S.ev(bz)[2][:,None],compute_uv=False)
                if any(abs(q[0]-bz[-1])<1e-7 and abs(q[2]-bz[0]+bz[n-1])<1e-6 for q in folds): end='repeats'; break
                out.setdefault('fold_amp',[]).append(np.exp(bz[0])-np.exp(bz[n-1]))
                folds.append((bz[-1],f2[0][-1] if f2 is not None else np.nan,bz[0]-bz[n-1],sv[-1],sv[-2],np.ptp(bz[:n]),max(abs(bz[:n]-bz[:n][::-1]).max(),abs(bz[n:2*n]-bz[n:2*n][::-1]).max())))
        z,t=zn,tn; lx,ly=z[:n],z[n:2*n]; d=np.diff(np.exp(lx)); rg=np.ptp(np.exp(lx)); iM,im=lx.argmax(),lx.argmin()
        P.append((z[-1],np.ptp(lx),max(d.max(),0)/rg,ly[iM]-ly[im],abs(np.diff(lx)).max(),z[0]-z[n-1])+((np.exp(z[0])-np.exp(z[n-1]),) if ends else ()))
        if it<4: ds=min(ds*1.4,dsmax)
        if z[-1]>Ton+1.5 or z[-1]>13: end='range'; break
    if P:                      # last state: contrast of x and y, and distance from its mirror image
        lx,ly=z[:n],z[n:2*n]; out['last']=(z[-1],np.ptp(lx),np.ptp(ly),max(abs(lx-lx[::-1]).max(),abs(ly-ly[::-1]).max()))
        if end=='small step' and P[-1][5]<=1e-3 and out['last'][3]<=1e-3:    # both ends are equal: the path would continue into its own mirror image
            end='near uniform state' if max(out['last'][1:3])<=1e-3 else 'near mirror-symmetric state'
    out.update(status='ok',end=end,path=np.array(P),folds=folds,Tmin=min([Ton]+[q[0] for q in P]+[q[0] for q in folds])); return out
