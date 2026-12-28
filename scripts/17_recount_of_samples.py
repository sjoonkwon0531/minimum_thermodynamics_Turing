"""Counts of the samples that the tests of Theorem 3, Eq. (S51), and Theorem 5 actually used. Runs the code of scripts 04b, 12, and 07 again."""
import os,numpy as np,time
S=os.path.dirname(os.path.abspath(__file__))+'/'  # needs the setup of the README (CS_WORKDIR)
# (a) proof steps: count the affinity ratio actually used
s=open(S+'04b_proof_steps_front_and_range.py').read(); s=s[:s.index("exec(open(wd+")]
s=s.replace("near=0; minT=9","near=0; minT=9; ACT=[]").replace("res['case1']+=1;","res['case1']+=1; ACT.append((Fc/(2*np.log((M+1)/(M-1))),f,M,Fc));").replace("res['case2']+=1;","res['case2']+=1; ACT.append((Fc/(2*np.log((M+1)/(M-1))),f,M,Fc));")
exec(s); a=np.array(ACT); print('kept',len(a),'nominal .999',(a[:,1]==.999).sum(),'actual .999',(abs(a[:,0]-.999)<1e-10).sum(),'capped at 12',(a[:,3]==12).sum(),'capped among nominal',((a[:,1]==.999)&(a[:,3]==12)).sum(),'M at floor',(a[:,2]==1.0001).sum(),'smallest ratio',a[:,0].min(),flush=True)
# (c) kernel test: constants
s=open(S+'12_optimality_and_short_interval.py').read(); i=s.index("# ---- B"); j=s.index("print('B: max")
s=s[i:j].replace("if u.max()==0: continue","tot[t%2]+=0\n    if u.max()==0: continue\n    tot[t%2]+=1; bet.append(beta); LL.append(L)")
tot=[0,0]; bet=[]; LL=[]; exec(s); print('kernel test evaluated',sum(tot),'step functions',tot[1],'max ratio %.12f'%worst,'beta max',max(bet),'L',min(LL),max(LL),flush=True)
# (b) closed systems
s=open(S+'07_closed_systems_and_figure2.py').read(); i=s.index("# %% [157]"); j=s.index("for F in (2.3,3.,5.)"); exec(s[i:j])
A=[np.c_[v,np.full(len(v),n),np.full(len(v),m)] for (n,m),v in R.items()]; o=np.vstack(A); gap=o[:,1]-2*np.log(np.sinh((o[:,4]+o[:,5])*o[:,0]/4)/np.sinh((o[:,4]-o[:,5])*o[:,0]/4))
print('closed total',len(o),'Lambda>.05',(o[:,0]>.05).sum(),'limit s=0',(o[:,2]==0).sum(),'finite',(o[:,2]>0).sum(),'violations all',(gap<0).sum(),'min gap',gap.min(),'finite & >.05',((o[:,2]>0)&(o[:,0]>.05)).sum(),'limit & >.05',((o[:,2]==0)&(o[:,0]>.05)).sum(),flush=True)
np.save(os.environ['CS_WORKDIR']+'/.cache/closed157.npy',o)
