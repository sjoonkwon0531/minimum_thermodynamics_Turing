import os,sys,time,numpy as np
wd=os.environ['CS_WORKDIR']
# (a) steps of the proof for two exchanged species, tested on random networks
rng=np.random.default_rng(2612); t0=time.time()
def net():
    n=rng.integers(1,5); m=np.where(rng.random(n)<.6,rng.uniform(0,5,n),0.); 
    if m.max()==0: m[rng.integers(n)]=rng.uniform(.5,5)
    M=max(m.max(),1.0001); s=rng.uniform(-1,1,n); s0=rng.uniform(-1,1); al=np.r_[s,s0]
    Fc=max(abs(s[e]-al).max() for e in np.where(m>0)[0])
    F0=2*np.log((M+1)/(M-1)); f=rng.choice([rng.uniform(.3,.99),.999]); k=min(f*F0,12)/Fc
    return m,s*k,s0*k,np.exp(rng.uniform(-6,6,n)),np.exp(rng.uniform(-6,6,2)),M,min(f*F0,12),f
res=dict(case1=0,case2=0,skipped=0); bad=dict(l=0,U=0,T=0,phi=0,Phi=0,c1=0); near=0; minT=9
for _ in range(20000):
    m,s,s0,p,k,M,Fc,f=net(); kA,kB=k; X=1.; Y=np.exp(-s0); q=p*np.exp(s)
    g=lambda x:p[:,None]*x**m[:,None]
    ab=lambda x:((g(x)*np.exp(s)[:,None]).sum(0),(g(x)*x).sum(0))
    H=lambda x:(lambda a,b:b/a)(*ab(np.atleast_1d(np.asarray(x,float))))
    lo,hi=-40.,40.
    for _i in range(70):
        c=(lo+hi)/2
        if H(np.exp(c))[0]<Y: lo=c
        else: hi=c
    lx=(lo+hi)/2; xY=np.exp(lx); l,r=sorted((0.,lx))
    if r-l<1e-3 or abs(lx)>35: res['skipped']+=1; continue
    UV=lambda x:(lambda a,b:((b-kA*(X-x))/a,(kB*Y+b)/(kB+a),a,b))(*ab(x))
    D=lambda c:(lambda z:z[0][0]-z[1][0])(UV(np.array([np.exp(c)])))
    a_,b_=l,r; sa=np.sign(D(a_))
    for _i in range(60):
        c=(a_+b_)/2
        if np.sign(D(c))==sa: a_=c
        else: b_=c
    xs=np.exp((a_+b_)/2); U,V,aa,bb=UV(np.array([xs])); ys=V[0]; Rs=kA*(xs-X); tol=1e-9
    if Y<=H(X)[0]:
        x=np.exp(np.linspace(l-1,r+1,301)); a,b=ab(x); el=(b+Rs)/a; ok=el>0
        if ok.sum()<20: res['skipped']+=1; continue
        res['case1']+=1; near+=f==.999; bad['l']+=(np.diff(el[ok])<=0).any()
        yy=np.exp(np.linspace(np.log(el[ok].min()),np.log(el[ok].max()),41)); phi=np.log(x/xs); psi=np.log(np.interp(yy,el[ok],x[ok])/xs)
        R=a[None]*yy[:,None]-b[None]; E=phi[None]*(R+kA*(X-x)[None])+psi[:,None]*(-R+kB*(Y-yy)[:,None])
        # el is steep near its zero, so psi is interpolated; allow its error of one grid step in x
        slack=abs(R-Rs)*np.log(x[1]/x[0])+abs(kB*(Y-yy)[:,None]-kB*(Y-ys))*np.log(x[1]/x[0])+tol*(a*yy[:,None]+b+kA*(X+x)); bad['c1']+=(E>slack).any()
    else:
        x=np.exp(np.linspace(0,lx,301)); U,V,a,b=UV(x); k_=U<Y*(1-1e-10)
        if k_.sum()<20 or xs/X-1<1e-9: res['skipped']+=1; continue
        res['case2']+=1; near+=f==.999
        x,U,a,b=x[k_],U[k_],a[k_],b[k_]; bad['U']+=(np.diff(U)<=0).any()
        gp=g(x); Rx=((gp*np.exp(s)[:,None]*Y*m[:,None])/x-gp*(1+m[:,None])).sum(0)-kA; RA=a*Y-b+kA*(X-x); d=x-xs; T=RA-d*Rx; sc=a*Y+b+kA*(X+x)
        up=d>0; bad['T']+=(T[up]/sc[up]<-tol).any()
        if up.any(): minT=min(minT,(T[up]/sc[up]).min())
        C=10*x.max()/ab(np.array([X]))[0][0]; phi=np.where(up,np.minimum(d*(Y-ys)/np.where(RA>0,RA,1e-300),C),d/a); bad['phi']+=(np.diff(phi)<-tol*abs(phi).max()).any()
        yy=np.linspace(H(X)[0],Y,41)[:,None]; P_=phi*(a*yy-b+kA*(X-x))-d*(yy-ys); sP=abs(phi)*(a*yy+b+kA*(X+x))+abs(d)*(yy+ys); bad['Phi']+=(P_>tol*sP).any()
print(res,'at 0.999 of the bound',near,'violations',bad,'min T/scale',minT,'t%.0f'%(time.time()-t0))
exec(open(wd+'/.cache/08_front_solution_pinned.py').read())
src=open(wd+'/.cache/09_independent_minimization.py').read(); exec(src[:src.index("if __name__")])
S=P(2,[(0,1),(1,0),(0,2),(2,1)],{3:{1:2}})
for R in (8,10,13): print('Schnakenberg, |log| <',R,[ '%.5f'%opt(S,R,sd,14,start=False,mg=1e-5)[0] for sd in(1,2,3)],flush=True)
q_=full(3,[(1,2,{1:1}),(1,3,{3:1})]); print('A-B(A), A-C(C)',[opt(q_,18,sd,40) for sd in (1,2)])