"""Extracted unchanged from the calculation record. Run cells in order.
The environment variable CS_WORKDIR must point to the work folder (see README)."""

# %% [157] Test the contrast bound in the closed (mass-conserving) model with stoichiometry m

import numpy as np
# Closed model: mU<->V (order 0) and mU+nU<->V+nU (order n), v + s*u = eta (s = d_u/(m d_v)).
# In 1D: d_u u'' = -m*f, f = a(u)*v - b(u) (production of U). Stationary half-waves: potential problem.
rng=np.random.default_rng(1)
def bound(L,n,m):  # smallest drive
    return 2*np.log(np.sinh((n+m)*L/4)/np.sinh((n-m)*L/4))
def run(n,m,N,K=3):
    out=[]
    for _ in range(N):
        dmu=rng.uniform(.3,9)
        nr=rng.integers(1,K+1)                     # number of catalysed routes, orders 0<n_e<=n
        ne=np.r_[0.,n,rng.uniform(0,n,nr-1)]
        lr=np.r_[0.,rng.uniform(0,1,nr)*dmu]       # ln(q/p) relative
        if rng.random()<.6: lr[1]=dmu
        if rng.random()<.3: lr=-lr
        lp=np.r_[0.,rng.normal(0,3,nr)]
        s=0. if rng.random()<.3 else np.exp(rng.uniform(-9,3))
        eta=np.exp(rng.uniform(-6,8))
        umax=min(eta/s if s>0 else 1e9, 1e4)
        u=np.exp(np.linspace(np.log(umax)-18,np.log(umax*(1-1e-9)),6001))
        v=eta-s*u
        P=np.exp(lp); Q=np.exp(lp+lr)
        G=u[:,None]**ne
        f=(G@Q)*v-(G@P)*u**m
        sg=np.sign(f); z=np.where(sg[1:]*sg[:-1]<0)[0]
        if len(z)<3: continue
        # potential W' = f ; du u''=-m f -> oscillation about minima of  +W (centre where f decreasing through 0 -> f'<0?) 
        W=np.r_[0,np.cumsum(.5*(f[1:]+f[:-1])*np.diff(u))]
        # d u''=-m f: "energy" d u'^2/2+m W = const, centres are minima of W: f goes - to +
        for k in z:
            if sg[k]<0:
                # max energy: smaller of the neighbouring maxima of W
                l=[j for j in z if j<k and sg[j]>0]; r=[j for j in z if j>k and sg[j]>0]
                if not l or not r: continue
                l=l[-1]; r=r[0]; top=min(W[l],W[r])
                for fr in (1-1e-6,.9,.5,.1,.01):
                    E=W[k]+fr*(top-W[k])
                    iL=k-np.argmax(W[k:l-1 if l>0 else None:-1]>=E); iR=k+np.argmax(W[k:r+2]>=E)
                    if iL==k or iR==k: continue
                    # linear interpolation inward (conservative: inner points)
                    L=np.log(u[iR]/u[iL])
                    cat=ne>0
                    d=lr[:,None]-lr[None]; Fc=np.abs(d)[cat].max()
                    out.append((L,Fc,s*u[iR]/eta,fr))
    return np.array(out)
R={}
for n,m in [(2,1),(3,1),(4,2),(3,2),(5,1)]:
    o=run(n,m,60000); R[n,m]=o
    big=o[o[:,0]>.05]
    gap=big[:,1]-bound(big[:,0],n,m)
    L15=big[:,0]*m-big[:,1]
    print(n,m,len(o),"min gap",gap.min(),"viol",(gap<-0.01).sum(),"min Fc",o[:,1].min(),"F0",2*np.log((n+m)/(n-m)),"earlier bound slack min",-L15.max())
for F in (2.3,3.,5.):
    from math import acosh,exp,tanh
    L=2*acosh((exp(F/2)-1)/2); print(F,"earlier",tanh(F/2),"new",tanh(L/2),L)


# %% [159] Redraw figure 2 of the Letter with a contrast panel

import sys, os, pickle, shutil, numpy as np
wd=os.environ['CS_WORKDIR']; sys.path.insert(0,wd); pass
import sjfig, matplotlib.pyplot as plt
check_figure=lambda *a,**k:None  # layout check only
P=sjfig.PALETTE; BD=2*np.log(3)
R_=pickle.load(open(wd+'/.cache/bruss_branches.pkl','rb')); o2=pickle.load(open(wd+'/.cache/fold_search.pkl','rb'))['2x']
Ac=np.array([q['Ac'] for q in R_]);Am=np.array([q['Amin'] for q in R_])
sel=[q for q in R_ if q['Amin']<.93*q['Ac'] and q['Ac']<4 and q['path'][-1,0]>q['Ac']]; ex=min(sel,key=lambda q:q['Ac']); P0=ex['path']; i=np.argmin(P0[:,0]); mx=P0[:,1].max()
pts=np.load(wd+'/.cache/amp_pts.npy'); q=pts[pts[:,0]>.02]
Fm=lambda A,M:2*np.log(np.sinh((M+1)*A/4)/np.sinh((M-1)*A/4)); Ff=lambda A:np.log(1.5*(1+np.exp(A))*(1+np.exp(-A)+2/(1+np.exp(A))))
print(len(R_),len(o2),ex['Ac'],ex['Amin'],len(pts),len(q),'min excess',(q[:,1]-Fm(q[:,0],2)).min(),'beyond front',(q[:,1]<Ff(q[:,0])-1e-6).sum())
fig,ax=sjfig.figure("paper",width=178,aspect=0.37,ncols=3)
a=ax[0]; a.axvspan(1.5,BD,color=P['light'],alpha=.6,lw=0)
a.plot(P0[:i+1,0],P0[:i+1,1],color=P['key'],ls='--',label="Pattern, before fold"); a.plot(P0[i:,0],P0[i:,1],color=P['key'],label="Pattern, after fold")
a.plot([1.5,ex['Ac']],[0,0],color='black',lw=1.6,label="Uniform state"); a.plot([P0[i,0]],[P0[i,1]],'o',color=P['contrast'],ms=5,label="Fold")
a.text(1.85,mx*.45,"No pattern",ha='center',va='center')
a.set(xlim=(1.5,ex['Ac']+.6),ylim=(-.05*mx,1.75*mx),xticks=[1.5,2,2.5,3],xlabel="Cycle affinity $\\Delta\\mathit{\\mu}$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Relative pattern amplitude"); a.legend(loc="upper right")
b=ax[1]; b.axhspan(0,BD,color=P['light'],alpha=.6,lw=0); b.plot([2,9],[2,9],color='black',lw=.8,ls='--')
b.plot(Ac[Ac<9],Am[Ac<9],'o',ms=2.2,color=P['key'],mew=0,label="One species exchanged",rasterized=True)
b.plot([r['Fc'] for r in o2 if r['Fc']<9],[r['F'] for r in o2 if r['Fc']<9],'s',ms=2.4,color=P['contrast'],mew=0,label="Both species exchanged",rasterized=True)
b.text(8.8,1.75,"Below the bound",ha='right',va='center')
b.set(xlim=(2,9),ylim=(1.4,10.5),xlabel="Drive at linear onset ($\\mathit{k}_B\\mathit{T}$)",ylabel="Lowest drive with a pattern ($\\mathit{k}_B\\mathit{T}$)"); b.legend(loc="upper left",markerscale=2)
c=ax[2]; A=np.linspace(1e-3,8,800); g=np.random.default_rng(0).permutation(len(q))[:12000]
c.plot(q[g,1],q[g,0],'o',ms=1.6,mew=0,color=P['sky'],rasterized=True,label="Patterns")
c.plot(Fm(A,2),A,color=P['key'],label="Bound, Eq. (15)"); c.plot(Ff(A),A,color=P['contrast'],ls='--',lw=1,label="Sharp fronts"); c.plot([0,8],[0,8],color='black',ls=(0,(1,1)),lw=1.2,label="$\\Lambda$ = $\\mathit{F}_c$")
c.axvspan(0,BD,color=P['light'],alpha=.6,lw=0)
c.set(xlim=(1.4,7),ylim=(0,7),xlabel="Loop affinity $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Log contrast $\\Lambda$"); c.legend(loc="lower right",markerscale=3,frameon=True,framealpha=.9,edgecolor='none')
sjfig.label_panels(fig,ax)
# Shows: Finite-amplitude patterns and the bounds: a subcritical branch with its fold; lowest drive with a pattern against drive at onset; pattern contrast against drive with the proved limit. No pattern lies beyond the limits.
# Changed: a third panel with the contrast of computed patterns and its proved limit is added.
# Methods:
# 1. Stationary half-wavelength patterns of two-species networks with second-order autocatalysis were followed by arc-length continuation from the linear onset.
# 2. Left: one reversible Brusselator with a subcritical onset; amplitude is the end-to-end difference of the activator divided by its uniform value.
# 3. Middle: random rate constants, exchange strengths and diffusivities; the vertical axis is the smallest drive reached along each branch.
# 4. Right: logarithm of the ratio of largest to smallest activator activity, for a random subset of states along the branches with one species exchanged.
# 5. Solid line: proved limit. Dashed: planar front at constant activity of the second species, from the equal-area condition. Dotted: contrast equal to drive.
fig.savefig("prl_fig2.pdf",dpi=600); check_figure(fig,"prl_fig2.pdf",final_width_in=7.0,min_pt=7); fig.savefig(wd+"/.cache/f2.png",dpi=200); plt.close(fig)


# %% [161] Adjust the legend of the contrast panel and save

fig,ax=sjfig.figure("paper",width=178,aspect=0.37,ncols=3)
a=ax[0]; a.axvspan(1.5,BD,color=P['light'],alpha=.6,lw=0)
a.plot(P0[:i+1,0],P0[:i+1,1],color=P['key'],ls='--',label="Pattern, before fold"); a.plot(P0[i:,0],P0[i:,1],color=P['key'],label="Pattern, after fold")
a.plot([1.5,ex['Ac']],[0,0],color='black',lw=1.6,label="Uniform state"); a.plot([P0[i,0]],[P0[i,1]],'o',color=P['contrast'],ms=5,label="Fold")
a.text(1.85,mx*.45,"No pattern",ha='center',va='center')
a.set(xlim=(1.5,ex['Ac']+.6),ylim=(-.05*mx,1.75*mx),xticks=[1.5,2,2.5,3],xlabel="Cycle affinity $\\Delta\\mathit{\\mu}$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Relative pattern amplitude"); a.legend(loc="upper right")
b=ax[1]; b.axhspan(0,BD,color=P['light'],alpha=.6,lw=0); b.plot([2,9],[2,9],color='black',lw=.8,ls='--')
b.plot(Ac[Ac<9],Am[Ac<9],'o',ms=2.2,color=P['key'],mew=0,label="One species exchanged",rasterized=True)
b.plot([r['Fc'] for r in o2 if r['Fc']<9],[r['F'] for r in o2 if r['Fc']<9],'s',ms=2.4,color=P['contrast'],mew=0,label="Both species exchanged",rasterized=True)
b.text(8.8,1.75,"Below the bound",ha='right',va='center')
b.set(xlim=(2,9),ylim=(1.4,10.5),xlabel="Drive at linear onset ($\\mathit{k}_B\\mathit{T}$)",ylabel="Lowest drive with a pattern ($\\mathit{k}_B\\mathit{T}$)"); b.legend(loc="upper left",markerscale=2)
c=ax[2]; c.axvspan(0,BD,ymax=.62,color=P['light'],alpha=.6,lw=0)
c.plot(q[g,1],q[g,0],'o',ms=1.6,mew=0,color=P['sky'],rasterized=True,label="Computed patterns")
c.plot(Fm(A,2),A,color=P['key'],label="Proved bound"); c.plot(Ff(A),A,color=P['contrast'],ls='--',lw=1,label="Sharp fronts, uniform $\\mathit{a}_B$"); c.plot([0,8],[0,8],color='black',ls=(0,(1,1)),lw=1.2,label="$\\Lambda$ = $\\mathit{F}_c$")
c.set(xlim=(1.4,7),ylim=(0,11),xticks=[2,3,4,5,6,7],yticks=[0,2,4,6,8,10],xlabel="Loop affinity $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)",ylabel="Log contrast $\\Lambda$"); c.legend(loc="upper left",markerscale=3)
sjfig.label_panels(fig,ax)
# Shows: Finite-amplitude patterns and the bounds: a subcritical branch with its fold; lowest drive with a pattern against drive at onset; pattern contrast against drive with the proved limit. No pattern lies beyond the limits.
# Changed: the legend of the third panel no longer covers the data.
# Methods:
# 1. Stationary half-wavelength patterns of two-species networks with second-order autocatalysis were followed by arc-length continuation from the linear onset.
# 2. Left: one reversible Brusselator with a subcritical onset; amplitude is the end-to-end difference of the activator divided by its uniform value.
# 3. Middle: random rate constants, exchange strengths and diffusivities; the vertical axis is the smallest drive reached along each branch.
# 4. Right: logarithm of the ratio of largest to smallest activator activity, for a random subset of states along the branches with one species exchanged.
# 5. Solid line: proved limit. Dashed: planar front at constant activity of the second species, from the equal-area condition. Dotted: contrast equal to drive.
fig.savefig("prl_fig2.pdf",dpi=600); check_figure(fig,"prl_fig2.pdf",final_width_in=7.0,min_pt=7); fig.savefig(wd+"/.cache/f2.png",dpi=200); plt.close(fig)


# %% [163] Reproduce the referee's counterexample and test the sharpened closed-system bound

import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
B=lambda L,n,m:2*np.log(np.sinh((n+m)*L/4)/np.sinh((n-m)*L/4))
# (1) negative order: f = p0 x^-2 (z0-x) + x^2 (z1-x), y uniform, front between x=1 and x=e^L, equal area
L=1.; r=np.exp(L)
# zeros at 1 and r: p0 (z0-1)+(z1-1)=0 ; p0 r^-2 (z0-r)+r^2 (z1-r)=0  -> for given p0 solve z0,z1
def z(p0):
    A=np.array([[p0,1],[p0/r**2,r**2]]); return np.linalg.solve(A,[p0+1,p0/r+r**3])
def area(lp):
    p0=np.exp(lp); z0,z1=z(p0); return quad(lambda x:p0*x**-2*(z0-x)+x**2*(z1-x),1,r)[0]
g=np.linspace(-10,14,400); a=[area(v) for v in g]
for i in range(399):
    if a[i]*a[i+1]<0:
        lp=brentq(area,g[i],g[i+1]); z0,z1=z(np.exp(lp))
        if z0>0 and z1>0:
            x=np.linspace(1,r,2001)[1:-1]; f=np.exp(lp)*x**-2*(z0-x)+x**2*(z1-x); W=np.cumsum(f)
            print("counterexample p0",np.exp(lp),"z",z0,z1,"Fc",abs(np.log(z1/z0)),"claimed bound n=2",B(1,2,1),"sign changes",(np.diff(np.sign(f))!=0).sum(),"potential one-signed",(W[1:-1]<0).all())
# (2) sharpened bound on random closed networks: m L + L_B <= 4 atanh(tanh(nL/4) tanh(Fc/4))
rng=np.random.default_rng(5); 
for n,m in [(2,1),(3,1),(4,2),(3,2),(5,1)]:
    S=[]
    for _ in range(25000):
        dmu=rng.uniform(.3,9); nr=rng.integers(1,4); ne=np.r_[0.,n,rng.uniform(0,n,nr-1)]; lr=np.r_[0.,rng.uniform(0,1,nr)*dmu]
        if rng.random()<.6: lr[1]=dmu
        lp=np.r_[0.,rng.normal(0,3,nr)]; s=np.exp(rng.uniform(-9,3)); eta=np.exp(rng.uniform(-6,8)); um=min(eta/s,1e4)
        u=np.exp(np.linspace(np.log(um)-18,np.log(um*(1-1e-9)),4001)); v=eta-s*u; G=u[:,None]**ne
        f=(G@np.exp(lp+lr))*v-(G@np.exp(lp))*u**m; sg=np.sign(f); zz=np.where(sg[1:]*sg[:-1]<0)[0]
        if len(zz)<3: continue
        W=np.r_[0,np.cumsum(.5*(f[1:]+f[:-1])*np.diff(u))]
        for k in zz:
            if sg[k]<0:
                l=[j for j in zz if j<k and sg[j]>0]; q=[j for j in zz if j>k and sg[j]>0]
                if not l or not q: continue
                l=l[-1]; q=q[0]; top=min(W[l],W[q])
                for fr in (1-1e-6,.9,.5,.1):
                    E=W[k]+fr*(top-W[k]); iL=k-np.argmax(W[k:l-1 if l>0 else None:-1]>=E)+1; iR=k+np.argmax(W[k:q+2]>=E)-1
                    if iR<=iL: continue
                    La=np.log(u[iR]/u[iL]); Lb=np.log(v[iL]/v[iR]); Fc=abs(lr[:,None]-lr[None])[ne>0].max()
                    S.append((La,Lb,Fc))
    S=np.array(S); S=S[S[:,0]>.05]; lhs=np.tanh((m*S[:,0]+S[:,1])/4); rhs=np.tanh(n*S[:,0]/4)*np.tanh(S[:,2]/4)
    print(n,m,len(S),"violations",(lhs>rhs).sum(),"max lhs/rhs",(lhs/rhs).max(),"max L_B/L",(S[:,1]/S[:,0]).max(),"violations if L_B counted twice (control)",(np.tanh((m*S[:,0]+2*S[:,1])/4)>rhs).sum())
F15=lambda A:np.log(1.5*(1+np.exp(A))*(1+np.exp(-A)+2/(1+np.exp(A))))
print("front minus bound, n=2 m=1:",[(A,round(F15(A)-B(A,2,1),4)) for A in (.74,1,2,4)])

