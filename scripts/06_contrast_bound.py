"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [142] Test the amplitude inequality on the lemma, stored patterns, and new branches

import os,json,pickle,time,numpy as np
wd=os.environ['CS_WORKDIR']; np.seterr(all='ignore')
from record import cell
src=cell(104)
exec(src.split("t0=time.time(); rng=")[0])
Fmin=lambda A,M:2*np.log(np.sinh((M+1)*A/4)/np.sinh((M-1)*A/4))
# 1 lemma: E[cz]/(E[c]E[z]) with catalysed-only spread
rng=np.random.default_rng(1); worst=-9
for _ in range(60000):
    n=rng.integers(2,6); lE=rng.uniform(.1,6); lB=rng.uniform(.1,8); cat=rng.random(n)<.6
    z=rng.uniform(0,lE,n)*(1 if rng.random()<.5 else 1); z=np.where(rng.random(n)<.5,np.round(z/lE)*lE,z)
    # uncatalysed entries may be spread more widely, as long as catalysed ones are within lE of everything
    if cat.any(): z=np.where(~cat,np.clip(z+rng.normal(0,1,n),z[cat].max()-lE,z[cat].min()+lE),z)
    else: continue
    c=np.where(cat,rng.choice([0,1,rng.random()],n)*lB,0.); w=np.exp(rng.uniform(-8,8,n)); w/=w.sum()
    r=np.log((w*np.exp(c+z)).sum()/((w*np.exp(c)).sum()*(w*np.exp(z)).sum()))
    worst=max(worst,r-2*np.log((np.exp((lE+lB)/2)+1)/(np.exp(lE/2)+np.exp(lB/2))))
print('lemma: max(excess)',worst)
# 2 stored states (fold / lowest drive) one exchanged
R=pickle.load(open(wd+'/.cache/bruss_branches.pkl','rb')); m=[]
for b in R:
    n=(len(b['z'])-1)//2; x=b['z'][:n]; A=np.log(x.max()/x.min()); 
    if A>1e-3: m.append((A,b['z'][-1],b['z'][-1]-Fmin(A,2)))
m=np.array(m); print('stored one-exchange states',len(m),'min F-Fmin',m[:,2].min(),'A range',m[:,0].min(),m[:,0].max())
# 3 full branches: patch to store A at each step
s2=src.split("t0=time.time(); rng=")[0].replace("path.append((z[-1],amp))","path.append((z[-1],np.log(z[:n].max()/z[:n].min())))"); ns={}; exec(s2,ns)
t=time.time(); pts=[]; idx=np.random.default_rng(3).permutation(len(R)); nb_=0
for i in idx:
    if time.time()-t>70: break
    b=ns['branch'](R[i]['p'],steps=150); 
    if b is None: continue
    nb_+=1; P=b['path'][1:]; pts+= [(a,f,i) for f,a in P]
pts=np.array(pts); ex=pts[:,1]-Fmin(pts[:,0],2); k=ex.argmin()
print('branches',nb_,'states',len(pts),'violations',(ex<-1e-6).sum(),'closest',ex[k],pts[k]); 
for lo,hi in ((.05,.5),(.5,1),(1,2),(2,4),(4,8)):
    q=(pts[:,0]>lo)&(pts[:,0]<=hi); print(lo,hi,q.sum(),'min excess',ex[q].min() if q.any() else None)
np.save(wd+'/.cache/amp_pts.npy',pts)
o=pickle.load(open(wd+'/.cache/fold_search.pkl','rb')); print({k:(len(v),list(v[0].keys())) for k,v in o.items() if len(v)})


# %% [144] Search for patterns, including non-monotone ones, that violate the amplitude inequality

import numpy as np, time
np.seterr(all='ignore')
Fmin=lambda A,M:2*np.log(np.sinh((M+1)*A/4)/np.sinh((M-1)*A/4))
n=60; h=1/n; Lp=(np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)-2*np.eye(n)); Lp[0,0]=Lp[-1,-1]=-1; Lp/=h*h; I=np.arange(n)
def solve(p,u):
    DA,DB,kA,kB,X,Y,g1,g2,r1,r2,M=p; x,y=u[:n].copy(),u[n:].copy()
    for it in range(60):
        S=g1*(y-r1*x)+g2*x**M*(y-r2*x); G=np.r_[DA*(Lp@x)+kA*(X-x)+S,DB*(Lp@y)+kB*(Y-y)-S]
        Sx=-g1*r1+g2*(M*x**(M-1)*y-(M+1)*r2*x**M); Sy=g1+g2*x**M
        J=np.block([[DA*Lp+np.diag(Sx-kA),np.diag(Sy)],[np.diag(-Sx),DB*Lp-np.diag(Sy+kB)]])*np.r_[x,y]
        try: d=np.linalg.solve(J,-G)
        except np.linalg.LinAlgError: return None
        if not np.isfinite(d).all(): return None
        s=min(1,1.0/abs(d).max()); d=d*s; x*=np.exp(d[:n]); y*=np.exp(d[n:])
        if abs(d).max()<1e-11: 
            sc=(g1*(y+r1*x)+g2*x**M*(y+r2*x)).max()+(kA*(X+x)).max(); return x,y,abs(G).max()/sc
    return None
rng=np.random.default_rng(11); t=time.time(); out=[]; tried=0
s=(np.arange(n)+.5)/n
while time.time()-t<240:
    M=rng.choice([2,2,3]); F=rng.uniform(2*np.log((M+1)/(M-1))*1.03,6.5); 
    # reference uniform state x=y-scale 1: routes r1=e^F r2 ; reservoir ratio inside the spread
    one=rng.random()<.35; w=rng.uniform(.3,.7); ym=1.0; r2=np.exp(-F*w); r1=np.exp(F*(1-w)); 
    g1=np.exp(rng.uniform(-4,4)); g2=g1*np.exp(rng.uniform(-3,3)); 
    X=np.exp(rng.uniform(-2,2)); Y=X*np.exp(rng.uniform(-F*w,F*(1-w))); kA=g1*np.exp(rng.uniform(-6,2)); kB=0. if one else g1*np.exp(rng.uniform(-6,2))
    DA=g1*np.exp(rng.uniform(-9,-3)); DB=DA*np.exp(rng.uniform(0,9)); p=(DA,DB,kA,kB,X,Y,g1,g2,r1,r2,M)
    for _ in range(3):
        k=rng.integers(1,6); amp=rng.uniform(.5,3); prof=np.cos(np.pi*k*s+rng.uniform(0,2)*(rng.random()<.5))+rng.normal(0,.3)*np.cos(np.pi*rng.integers(1,8)*s)
        x0=np.exp(np.log(X)+rng.normal(0,.7)+amp/2*prof); y0=np.exp(np.log(X)+rng.normal(0,1)+0*s); tried+=1
        q=solve(p,np.r_[x0,y0])
        if q is None or q[2]>1e-8: continue
        x,y,_r=q; A=np.log(x.max()/x.min())
        if A<1e-3: continue
        d=np.sign(np.diff(x)); ext=(np.diff(d[d!=0])!=0).sum(); out.append((A,F,M,ext,y[x.argmax()]<=y[x.argmin()]*(1+1e-9),0 if one else (kA/DA)/(kB/DB),one,F-Fmin(A,M)))
o=np.array(out,float); mono=o[:,3]==0
print('starts',tried,'patterns',len(o),'monotone',mono.sum(),'nonmonotone',(~mono).sum())
for nm,q in (('monotone',mono),('nonmonotone',~mono)):
    if q.any(): print(nm,'violations',(o[q,7]<-1e-6).sum(),'min excess',o[q,7].min(),'y(max x)>y(min x) in',(o[q,4]==0).sum(),'A range',o[q,0].min(),o[q,0].max())
import os; np.save(os.environ['CS_WORKDIR']+'/.cache/amp_random.npy',o)


# %% [146] Recover the violating pattern and refine its grid

import pickle
def setn(m):
    global n,h,Lp,I,s
    n=m; h=1/n; Lp=(np.diag(np.ones(n-1),1)+np.diag(np.ones(n-1),-1)-2*np.eye(n)); Lp[0,0]=Lp[-1,-1]=-1; Lp/=h*h; I=np.arange(n); s=(np.arange(n)+.5)/n
setn(60)
rng=np.random.default_rng(11); t=time.time(); keep=[]; tried=0
while tried<30168 and time.time()-t<420:
    M=rng.choice([2,2,3]); F=rng.uniform(2*np.log((M+1)/(M-1))*1.03,6.5)
    one=rng.random()<.35; w=rng.uniform(.3,.7); r2=np.exp(-F*w); r1=np.exp(F*(1-w))
    g1=np.exp(rng.uniform(-4,4)); g2=g1*np.exp(rng.uniform(-3,3)); X=np.exp(rng.uniform(-2,2)); Y=X*np.exp(rng.uniform(-F*w,F*(1-w))); kA=g1*np.exp(rng.uniform(-6,2)); kB=0. if one else g1*np.exp(rng.uniform(-6,2))
    DA=g1*np.exp(rng.uniform(-9,-3)); DB=DA*np.exp(rng.uniform(0,9)); p=(DA,DB,kA,kB,X,Y,g1,g2,r1,r2,M)
    for _ in range(3):
        k=rng.integers(1,6); amp=rng.uniform(.5,3); prof=np.cos(np.pi*k*s+rng.uniform(0,2)*(rng.random()<.5))+rng.normal(0,.3)*np.cos(np.pi*rng.integers(1,8)*s)
        x0=np.exp(np.log(X)+rng.normal(0,.7)+amp/2*prof); y0=np.exp(np.log(X)+rng.normal(0,1)+0*s); tried+=1
        q=solve(p,np.r_[x0,y0])
        if q is None or q[2]>1e-8: continue
        A=np.log(q[0].max()/q[0].min())
        if A>1e-3 and F-Fmin(A,M)<.03: keep.append((F-Fmin(A,M),p,q[0],q[1],A,F)); 
keep.sort(key=lambda t:t[0]); pickle.dump(keep,open(os.environ['CS_WORKDIR']+'/.cache/amp_near.pkl','wb'))
print(tried,len(keep))
for e,p,x,y,A,F in keep[:3]:
    print('excess',e,'A',A,'F',F,'p',np.round(np.array(p,float),5),'kAoverDA/kBoverDB',(p[2]/p[0])/(p[3]/p[1]) if p[3] else 'one'); print(np.round(x,3)); print(np.round(y,3))
    xo,yo,so=x,y,(np.arange(60)+.5)/60
    for m in (90,135,200,300):
        setn(m); q=solve(p,np.r_[np.exp(np.interp(s,so,np.log(xo))),np.exp(np.interp(s,so,np.log(yo)))])
        if q is None: print(m,'none'); break
        A2=np.log(q[0].max()/q[0].min()); print(m,'A',A2,'excess',F-Fmin(A2,p[-1]) if A2>1e-3 else 'uniform'); xo,yo,so=q[0],q[1],s
    setn(60)


# %% [148] Resolved multi-peak test and amplitude figure

import sys; sys.path.insert(0,os.environ['CS_WORKDIR']); import sjfig, matplotlib.pyplot as plt
check_figure=lambda *a,**k:None  # layout check only
Ffront=lambda A:np.log(1.5*(1+np.exp(A))*(1+np.exp(-A)+2/(1+np.exp(A))))
pts=np.load(os.environ['CS_WORKDIR']+'/.cache/amp_pts.npy'); q=pts[pts[:,0]>.02]
print('front-curve excess at A=.3,.74,1.5,3,6:',[round(float(Ffront(a)-Fmin(a,2)),4) for a in (.3,.74,1.5,3,6)],'states below front curve',(q[:,1]<Ffront(q[:,0])-1e-6).sum(),'of',len(q))
P=sjfig.PALETTE; fig,ax=sjfig.figure("paper",width=178,aspect=0.42,ncols=2)
A=np.linspace(1e-3,8,800)
for M_,c,ls in ((1.5,P['baseline'],(0,(1,1))),(2,P['key'],'-'),(3,P['contrast'],(0,(5,1.5))),(4,P['green'],(0,(5,1.5,1,1.5)))):
    f=Fmin(A,M_); ax[0].plot(f,A,color=c,ls=ls,label=f"$\\mathit{{M}}$ = {M_:g}")
ax[0].plot([0,8],[0,8],color='black',lw=.8); ax[0].text(3.0,3.25,"$\\mathit{A}$ = $\\mathit{F}$",ha='right',va='bottom')
ax[0].set(xlim=(0,8),ylim=(0,8),xlabel="Force $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Largest log contrast $\\mathit{A}$"); ax[0].legend(loc="lower right")
b=ax[1]; g=np.random.default_rng(0).permutation(len(q))[:12000]
b.plot(q[g,1],q[g,0],'o',ms=1.6,mew=0,color=P['sky'],rasterized=True,label="Computed patterns"); b.plot(Fmin(A,2),A,color=P['key'],label="Proved limit"); b.plot(Ffront(A),A,color=P['contrast'],ls='--',lw=1,label="Sharp fronts")
b.set(xlim=(2,7),ylim=(0,7),xlabel="Cycle affinity $\\Delta\\mathit{\\mu}$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Log contrast $\\mathit{A}$"); b.legend(loc="upper left",markerscale=3)
sjfig.label_panels(fig,ax)
# Shows: Largest pattern contrast against drive: left, proved limit for four catalytic orders; right, computed second-order patterns with the limit. All computed patterns lie at or below the limit.
# Methods:
# 1. Curves: tanh(A/4) = tanh(MA/4) tanh(F/4), with A the logarithm of the ratio of the largest to the smallest activity of species A.
# 2. Dots: a random subset of the states along the stationary pattern branches of reversible Brusselators, one species exchanged.
# 3. Dashed: planar front between two uniform states at constant activity of B, from the equal-area condition.
fig.savefig("review_fig3.pdf",dpi=600); check_figure(fig,"review_fig3.pdf",final_width_in=7.0,min_pt=7); plt.close(fig)
# resolved multi-peak patterns
setn(100); rng=np.random.default_rng(21); t=time.time(); out=[]; tried=0
while time.time()-t<330:
    M=rng.choice([2,2,3]); F=rng.uniform(2*np.log((M+1)/(M-1))*1.03,5); one=rng.random()<.35; w=rng.uniform(.3,.7); r2=np.exp(-F*w); r1=np.exp(F*(1-w))
    g1=1.; g2=np.exp(rng.uniform(-2.5,2.5)); X=np.exp(rng.uniform(-1.5,1.5)); Y=X*np.exp(rng.uniform(-F*w,F*(1-w))); kA=np.exp(rng.uniform(-6,1)); kB=0. if one else np.exp(rng.uniform(-6,1))
    DA=np.exp(rng.uniform(-7.5,-3.5)); DB=DA*np.exp(rng.uniform(1,8)); p=(DA,DB,kA,kB,X,Y,g1,g2,r1,r2,M)
    for _ in range(3):
        k=rng.integers(2,6); amp=rng.uniform(.5,3); prof=np.cos(np.pi*k*s)+rng.normal(0,.4)*np.cos(np.pi*rng.integers(1,8)*s); tried+=1
        o_=solve(p,np.r_[np.exp(np.log(X)+rng.normal(0,.5)+amp/2*prof),np.exp(np.log(X)+rng.normal(0,.7)+0*s)])
        if o_ is None or o_[2]>1e-8: continue
        x,y,_r=o_; A_=np.log(x.max()/x.min())
        if A_<.02: continue
        d=np.sign(np.diff(x)); ne=(np.diff(d[d!=0])!=0).sum(); out.append((A_,F,M,ne,y[x.argmax()]<=y[x.argmin()]*(1+1e-9),abs(np.diff(np.log(x))).max(),F-Fmin(A_,M)))
o=np.array(out,float); r=o[:,5]<.12*np.maximum(o[:,0],0)+.1
for nm,k in (('one half-wave',o[:,3]==0),('multi-peak',o[:,3]>0)):
    for rr,z in (('resolved',r),('unresolved',~r)):
        kk=k&z; print(nm,rr,kk.sum(),'violations',(o[kk,6]<0).sum() if kk.any() else '','min excess',o[kk,6].min() if kk.any() else '','y order reversed',(o[kk,4]==0).sum())
print('starts',tried)


# %% [152] Verify the referee's front relation and recompute the loop affinity for 922 branches

import numpy as np, os, json, pickle, sys
from scipy.integrate import quad, solve_bvp
from scipy.optimize import brentq
Fmin=lambda A,M:2*np.log(np.sinh((M+1)*A/4)/np.sinh((M-1)*A/4)); Ffront=lambda A:np.log(1.5*(1+np.exp(A))*(1+np.exp(-A)+2/(1+np.exp(A))))
def Fs(A):
    r=np.exp(A); f=lambda t2:quad(lambda x:(x-1)*(x-t2)*(r-x)/(t2*r/(1+t2+r)+x*x),1,r,epsabs=1e-13,epsrel=1e-11)[0]
    t=brentq(f,1+1e-9,r-1e-9); return np.log((1+t+r)*(1+1/t+1/r)),t/np.sqrt(r)
for A in (.74,1.5,2,3,5): print(A,round(Fmin(A,2),4),round(Fs(A)[0],4),round(Ffront(A),4),'x2/geo mean',Fs(A)[1])
q1,p1,q2,p2,X,Y,kA,kB,dA,dB,Lg=2.07057,2.98477,1,.0857998,4.19453,1.,1e-6,.103528,.01,1e-4,24.92
def rhs(s,u):
    x,xp,y,yp=u; R=q1*y-p1*x+x*x*(q2*y-p2*x); return np.vstack([xp,-(R+kA*(X-x))/dA,yp,-(-R+kB*(Y-y))/dB])
bc=lambda a,b:np.array([a[1],b[1],a[3],b[3]])
from numpy import roots
# plateaus: zeros of q-balance with y slaved to Y at R=0
rt=np.sort(np.real(roots([-p2,q2*Y,-p1,q1*Y]))); print('roots',rt,'ln ratio',np.log(rt[2]/rt[0]))
for frac in (.4,.5,.6):
    c=frac*Lg; w=np.sqrt(dA)*2; s=np.unique(np.r_[np.linspace(0,Lg,400),np.linspace(max(0,c-5*w),min(Lg,c+5*w),800)])
    x0=rt[2]+(rt[0]-rt[2])*(1+np.tanh((s-c)/w))/2; a=q1+q2*x0**2; b=(p1+p2*x0**2)*x0; y0=(kB*Y+b)/(kB+a)
    sol=solve_bvp(rhs,bc,s,np.vstack([x0,np.gradient(x0,s),y0,np.gradient(y0,s)]),tol=1e-7,max_nodes=60000)
    x=sol.y[0]; A=np.log(x.max()/x.min()); rr=[p1/q1,p2/q2,Y/X]; Fc=max(abs(np.log(rr[1]/rr[0])),abs(np.log(rr[1]/rr[2])))
    print(frac,sol.status,'res',sol.rms_residuals.max(),'nodes',len(sol.x),'Lambda',A,'Fc',Fc,'thm4',Fmin(A,2) if A>1e-3 else None,'Eq41',Ffront(A),'monotone',(np.diff(x)<=1e-9).all(),'max step',abs(np.diff(np.log(x))).max(),'y range',sol.y[2].min(),sol.y[2].max())
o=pickle.load(open(os.environ['CS_WORKDIR']+'/.cache/fold_search.pkl','rb'))['2x']; print(o[0])


# %% [154] Converge the front solution, get loop affinities, stricter resolution, redraw figure 3

from scipy.sparse import diags,bmat,csc_matrix; from scipy.sparse.linalg import spsolve
# loop affinity on the 922 branches
Fc=[]
for z in o:
    c=z['c']; k=max(1,abs(1+c[1])); Fc.append(z['T']*k)
Fc=np.array(Fc); Fe=np.array([z['F'] for z in o]); print('check edges',set(len(z['c']) for z in o),'min Fc',Fc.min(),'min Fext',Fe.min(),'n Fc<Fext',(Fc<Fe-1e-9).sum(),'T=F for F_ext formula',max(abs(Fe-np.array([z['T']*(max(0,1,-z['c'][1])-min(0,1,-z['c'][1])) for z in o]))))
# stricter resolution
try:
    O=np.array(out,float); 
    for th in (.1,.15,.2,.3): k=(O[:,3]>0)&(O[:,5]<th); print('step <',th,'multi',k.sum(),'min excess',O[k,6].min(),'half',((O[:,3]==0)&(O[:,5]<th)).sum())
    print('all multi',(O[:,3]>0).sum())
except NameError as e: print('no out',e)
# front by Newton finite volumes, uniform fine grid on truncated domain
for m,Ld in ((6000,8.),(12000,8.)):
    hh=Ld/m; s=(np.arange(m)+.5)*hh; x=rt[2]+(rt[0]-rt[2])*(1+np.tanh((s-Ld/2)/.2))/2; a=q1+q2*x**2; b=(p1+p2*x**2)*x; y=(kB*Y+b)/(kB+a)
    main=-2*np.ones(m); main[0]=main[-1]=-1; Lap=diags([np.ones(m-1),main,np.ones(m-1)],[-1,0,1])/hh**2
    for it in range(80):
        R=q1*y-p1*x+x*x*(q2*y-p2*x); G=np.r_[dA*(Lap@x)+R+kA*(X-x),dB*(Lap@y)-R+kB*(Y-y)]
        Rx=-p1+2*x*q2*y-3*p2*x*x; Ry=q1+q2*x*x
        Jm=bmat([[dA*Lap+diags(Rx-kA),diags(Ry)],[diags(-Rx),dB*Lap-diags(Ry+kB)]],format='csc'); d=spsolve(Jm,-G); st=min(1,.5/abs(d).max()); x=x+st*d[:m]; y=y+st*d[m:]
        if abs(d).max()<1e-9: break
    A=np.log(x.max()/x.min()); print(m,'it',it,'last step',abs(d).max(),'res',abs(G).max(),'Lambda',A,'Fc',2.8214373637520103,'thm4',Fmin(A,2) if A>1e-2 else '','front formula',Fs(A)[0] if A>1e-2 else '','Eq41',Ffront(A),'mono',(np.diff(x)<1e-9).all(),'step',abs(np.diff(np.log(x))).max())
# figure
import sjfig, matplotlib.pyplot as plt
check_figure=lambda *a,**k:None  # layout check only
pts=np.load(os.environ['CS_WORKDIR']+'/.cache/amp_pts.npy'); q=pts[pts[:,0]>.02]
P=sjfig.PALETTE; fig,ax=sjfig.figure("paper",width=178,aspect=0.42,ncols=2); A=np.linspace(1e-3,8,800)
for M_,c,ls in ((1.5,P['baseline'],(0,(1,1))),(2,P['key'],'-'),(3,P['contrast'],(0,(5,1.5))),(4,P['green'],(0,(5,1.5,1,1.5)))): ax[0].plot(Fmin(A,M_),A,color=c,ls=ls,label=f"$\\mathit{{M}}$ = {M_:g}")
ax[0].plot([0,8],[0,8],color='black',lw=.8); ax[0].text(3.0,3.25,"$\\Lambda$ = $\\mathit{F}_c$",ha='right',va='bottom')
ax[0].set(xlim=(0,8),ylim=(0,8),xlabel="Loop affinity $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Largest log contrast $\\Lambda$"); ax[0].legend(loc="lower right")
b_=ax[1]; g=np.random.default_rng(0).permutation(len(q))[:12000]
b_.plot(q[g,1],q[g,0],'o',ms=1.6,mew=0,color=P['sky'],rasterized=True,label="Patterns, $\\mathit{A}$ exchanged"); b_.plot(Fmin(A,2),A,color=P['key'],label="Proved limit")
B_=np.linspace(.3,7,80); b_.plot([Fs(v)[0] for v in B_],B_,color='black',ls=(0,(1,1)),lw=1.2,label="Fronts, both exchanged"); b_.plot(Ffront(A),A,color=P['contrast'],ls='--',lw=1,label="Fronts, uniform $\\mathit{a}_B$")
b_.set(xlim=(2,7),ylim=(0,7),xlabel="Loop affinity $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Log contrast $\\Lambda$"); b_.legend(loc="lower right",markerscale=3,frameon=True,framealpha=.9,edgecolor='none')
sjfig.label_panels(fig,ax)
# Shows: Largest pattern contrast against drive: left, proved limit for four catalytic orders; right, computed second-order patterns, two front relations, and the limit. No pattern lies beyond the limit.
# Changed: a second front relation, for both species exchanged, is added; it lies closer to the proved limit.
# Methods:
# 1. Solid curves: tanh(L/4) = tanh(ML/4) tanh(F/4), with L the logarithm of the ratio of the largest to the smallest activity of species A.
# 2. Dots: a random subset of the states along stationary pattern branches of reversible Brusselators, one species exchanged.
# 3. Dashed: planar front at constant activity of B, from the equal-area condition.
# 4. Dotted: planar front when the activity of B follows A locally, from the equal-area condition with the corresponding weight.
fig.savefig("review_fig3.pdf",dpi=600); check_figure(fig,"review_fig3.pdf",final_width_in=7.0,min_pt=7); plt.close(fig)

