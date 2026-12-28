"""Smallest loop affinity F_c at a stationary onset for given networks (Fig. 1b and the table of smallest values).
The force is taken from cycles of reactions only, without the edges of diffusion. Two species: search 81 of script 02 with wider ranges.
Three and four species: search 91 of script 02 with a fixed number of samples and no time limit.
The parameters of every minimum are stored and checked with 60 digits: loop affinity, stability at K=0, instability at K>0.
Output: minimum_loop_affinity.json, the only source of the points in Fig. 1b and of the table. Usage: python 22_minimum_loop_affinity.py output_folder"""
import json, os, sys, time, itertools, numpy as np, multiprocessing as mp, mpmath as mm
from scipy.optimize import differential_evolution
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from record import cell
def one(old,new,s): assert s.count(old)==1,s.count(old); return s.replace(old,new)
s=cell(79); exec(one("for i in range(1,N+1):adj[0].append((i,0.,-i));adj[i].append((0,0.,-i))","pass",s[:s.index('t0=time.time()')]))
s=cell(81); s=s[:s.index('t0=time.time()')]
s=one("bd=[(-3,8)]*nc+[(-14,8)]*ne+[(-7,7)]*N+[(-14,12)]*N","bd=[(-6,14)]*nc+[(-14,14)]*ne+[(-10,10)]*N+[(-14,14)]*N",s); # margins: both conditions must hold by more than the rounding errors of the double-precision search
s=one("if s0>=0:pen+=10+min(s0,50)","tl=1e-7*np.abs(J/ph).max()\n        if s0>=-tl:pen+=10+min(s0/tl+1,50)",s); s=one("if d/sc>=0:pen+=5+5*min(d/sc,3)","if d/sc>=-1e-6:pen+=5+5*min(d/sc+1e-6,3)",s)
s=one("return q[1]","return dict(F=q[1],x=best.x)",s); exec(s); models=minF
two=[("Brusselator",[(0,1),(1,0),(1,2),(2,1)],{3:{1:2}},[[1,1,0,0],[0,0,1,1]]),("Schnakenberg",[(0,1),(1,0),(0,2),(2,1)],{3:{1:2}},[[1,1,0,0],[0,1,1,1]]),("Gray-Scott",[(0,2),(1,0),(2,1),(2,0)],{2:{1:2}},[[1,1,1,0],[1,0,0,1]])]
two+=[("Brusselator, order %g"%m,[(0,1),(1,0),(1,2),(2,1)],{3:{1:m}},[[1,1,0,0],[0,0,1,1]]) for m in (1.25,1.5,4,5)]
s=cell(83); exec(one("for i in range(1,N+1): G[:,0,i]=G[:,i,0]=0.   # diffusion acts as a bath edge of zero affinity","pass",s[:s.index('t0=time.time(); res=[]')]))
s=cell(91); exec(s[:s.index('t0=time.time()')]); t0=time.time()
A,B,C,D=1,2,3,4
nets=[("3 A-B(C) B-C(C)",3,[(A,B,{C:1}),(B,C,{C:1})]),("3 A-B(C2) B-C(C)",3,[(A,B,{C:2}),(B,C,{C:1})]),("4 A-B(C) B-C(D)",4,[(A,B,{C:1}),(B,C,{D:1})]),("3 A-B(A) A-C(B)",3,[(A,B,{A:1}),(A,C,{B:1})]),("3 A-B(A) A-C(C)",3,[(A,B,{A:1}),(A,C,{C:1})]),
      ("4 A-B(D) B-C(C)",4,[(A,B,{D:1}),(B,C,{C:1})]),("4 A-B(C) B-D(D)",4,[(A,B,{C:1}),(B,D,{D:1})]),("4 A-C(D) B-D(C)",4,[(A,C,{D:1}),(B,D,{C:1})]),("4 A-C(C) B-D(D)",4,[(A,C,{C:1}),(B,D,{D:1})])]
def check(N,E,m,p,q,mass,kd):
    """one-way rate constants p, q at the reference state with unit factors g; returns loop affinity and largest real parts at K=0 and K>0"""
    n=len(E); L=mm.zeros(N+1)
    for e,(u,v) in enumerate(E): L[u,u]+=p[e]; L[v,u]-=p[e]; L[v,v]+=q[e]; L[u,v]-=q[e]
    a=[mm.mpf(1)]+list(mm.lu_solve(L[1:,1:],-L[1:,0])); assert min(a)>0
    J=mm.zeros(N)
    for i in range(N):
        for k in range(N): J[i,k]=-L[i+1,k+1]*a[k+1]
    for e,(u,v) in enumerate(E):
        j=p[e]*a[u]-q[e]*a[v]
        for k in range(N):
            if m[e,k]:
                if u: J[u-1,k]-=j*mm.mpf(float(m[e,k]))
                if v: J[v-1,k]+=j*mm.mpf(float(m[e,k]))
    top=lambda X: max(mm.re(z) for z in mm.eig(X,left=False,right=False))
    s0,s1=[top(mm.diag([1/f for f in mass])*(J-c*mm.diag(kd))) for c in (0,1)]
    def walk(i,seen,acc,e0):
        u=E[e0][0]
        if i==u: return abs(acc)
        best=mm.mpf(0)
        for e,(x,y) in enumerate(E):
            if e==e0 or i not in (x,y): continue
            w=y if i==x else x
            if w not in seen: best=max(best,walk(w,seen|{w},acc+(1 if i==x else -1)*mm.log(p[e]/q[e]),e0))
        return best
    F=max(walk(E[e][1],{E[e][1]},mm.log(p[e]/q[e]),e) for e in range(n) if m[e].any())
    return float(F),float(s0),float(s1)
def run(i):
    mm.mp.dps=60
    if i<len(two):
        n,E,ms,c=two[i]; r=models(2,E,ms,c,n,seeds=4,maxiter=1500); N=2; x=[mm.mpf(float(v)) for v in r['x']]; nc=len(c); ne=len(E); m=np.zeros((ne,2))
        for e,d in ms.items():
            for k,o in d.items(): m[e,k-1]=o
        net=[sum(c[k][e]*mm.exp(x[k]) for k in range(nc)) for e in range(ne)]; p=[mm.exp(x[nc+e])+max(net[e],0) for e in range(ne)]; q=[mm.exp(x[nc+e])+max(-net[e],0) for e in range(ne)]; mass=[mm.exp(v) for v in x[-4:-2]]; kd=[mm.exp(v) for v in x[-2:]]
    else:
        n,N,c=nets[i-len(two)]; r=feas_min(n,N,c,seeds=(1,2),it=2500,nsamp=1000000,maxt=float('inf')); E,m,_=setup(N,c); x=[mm.mpf(float(v)) for v in r['x']]; ne=len(E)
        p=[mm.exp(v) for v in x[:ne]]; q=[mm.exp(v) for v in x[ne:2*ne]]; kd=[mm.exp(v) for v in x[2*ne:2*ne+N]]; mass=[mm.exp(v) for v in x[2*ne+N:]]
    F,s0,s1=check(N,E,m,p,q,mass,kd); Mt=float(abs(m).sum()); b=2*np.log((Mt+1)/(Mt-1)); assert abs(F-r['F'])<1e-8 and s0<0<s1 and F>b,(n,F,r['F'],s0,s1)
    return dict(name=n,species=N,order=Mt,Fc=F,bound=b,above_bound=F-b,largest_real_part_K0=s0,largest_real_part_K1=s1,reactions=E,parameters=[float(v) for v in x])
if __name__=='__main__':
    with mp.get_context('spawn').Pool() as P: out=P.map(run,range(len(two)+len(nets)),chunksize=1)
    json.dump(out,open(os.path.join(sys.argv[1],'minimum_loop_affinity.json'),'w'),indent=1)
    for o in out: print('%-24s M=%-5g F_c %.6f  bound %.6f  difference %.2e  largest real part at K=0: %.1e, at K>0: %.1e'%(o['name'],o['order'],o['Fc'],o['bound'],o['above_bound'],o['largest_real_part_K0'],o['largest_real_part_K1']))
