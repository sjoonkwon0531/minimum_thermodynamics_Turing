"""Figure 2 of the Letter and Figs. 2 and 3 of the review manuscript, from data/branches_first_mode.csv and data/branch_states_first_mode.npy."""
import os, sys, csv, json
try: here=os.path.dirname(os.path.abspath(__file__))
except NameError: here=HERE
sys.path.insert(0,here); data=os.path.join(here,'..','data')
import numpy as np, matplotlib.pyplot as plt, sjfig, turing_branches as tb
from scipy.integrate import quad
from scipy.optimize import brentq
P=sjfig.PALETTE; BD=2*np.log(3)
B=list(csv.DictReader(open(data+'/branches_first_mode.csv'))); B=[b for b in B if b['lowest_point'] in ('fold','onset')]
g=np.array([int(b['exchanged_both']) for b in B]); on=np.array([float(b['Fc_onset_fine']) for b in B]); lo=np.array([float(b['Fc_fold_fine'] or b['Fc_onset_fine']) for b in B])
S=np.load(data+'/branch_states_first_mode.npy'); q=S[(S[:,0]==0)&(S[:,4]<=1e-9)&(S[:,2]>.02)]
par=json.load(open(data+'/branch_parameters.json')); p=('one',*par['one'][1430]); o=tb.work(p,13.,96,ends=True,dsmax=.05); T=np.r_[o['T_on'],o['path'][:,0]]; am=np.r_[0,o['path'][:,6]/p[4]]; f=o['folds'][0]; i=int(np.argmin(T))
T=np.insert(T,i,f[0]); am=np.insert(am,i,o['fold_amp'][0]/p[4])   # the located fold, next to the lowest computed point
print('panels b: branches',(g==0).sum(),(g==1).sum(),'onset above 9:',(on>=9).sum(),'| c: monotonic states with contrast above 0.02:',len(q),'of these above 7:',(q[:,3]>7).sum(),'| a: onset %.4f fold %.4f (96 cells) %.4f (192 cells)'%(T[0],f[0],f[1]))
Fm=lambda A,M:2*np.log(np.sinh((M+1)*A/4)/np.sinh((M-1)*A/4)); F3=lambda A,x2:np.log((1+x2+np.exp(A))*(1+1/x2+np.exp(-A)))
Ff=lambda A:F3(A,(1+np.exp(A))/2)
def Fb(A):
    E=np.exp(A); I=lambda x2:quad(lambda x:(x-1)*(x-x2)*(E-x)/(x*x+x2*E/(1+x2+E)),1,E)[0]; return F3(A,brentq(I,1+1e-9*(E-1),E-1e-9*(E-1)))
def panel_a(a,lab):
    k=int(np.argmin(T)); mx=am.max(); a.axvspan(1.5,BD,color=P['light'],alpha=.6,lw=0)
    a.plot(T[:k+1],am[:k+1],color=P['key'],ls='--',label="Pattern, before fold"); a.plot(T[k:],am[k:],color=P['key'],label="Pattern, after fold")
    a.plot([1.5,T[0]],[0,0],color='black',lw=1.6,label="Stable uniform state"); a.plot(T[k],am[k],'o',color=P['contrast'],ms=5,label="Fold")
    a.text(1.85,mx*.45,"No pattern",ha='center',va='center')
    a.set(xlim=(1.5,T[0]+.6),ylim=(-.05*mx,1.85*mx),xticks=[1.5,2,2.5,3],xlabel=lab,ylabel="Relative pattern amplitude"); a.legend(loc="upper right")
def panel_b(b,x,y):
    b.axhspan(0,BD,color=P['light'],alpha=.6,lw=0); b.plot([2,9],[2,9],color='black',lw=.8,ls='--'); k=on<9
    b.plot(on[k&(g==0)],lo[k&(g==0)],'o',ms=2.2,color=P['key'],mew=0,label="One species exchanged",rasterized=True)
    b.plot(on[k&(g==1)],lo[k&(g==1)],'s',ms=2.4,color=P['contrast'],mew=0,label="Both species exchanged",rasterized=True)
    b.text(8.8,1.75,"No pattern",ha='right',va='center'); b.set(xlim=(2,9),ylim=(1.4,10.5),yticks=[2,4,6,8,10],xlabel=x,ylabel=y); b.legend(loc="upper left",markerscale=2)
A=np.linspace(1e-3,8,800); KT=" ($\\mathit{k}_B\\mathit{T}$)"
def dots(c): c.plot(q[:,3],q[:,2],'o',ms=1.4,mew=0,color=P['sky'],rasterized=True,label="Computed half-waves")
fig,ax=sjfig.figure("paper",width=178,aspect=0.37,ncols=3,gridspec_kw={"width_ratios":[1,1,1.25]})
panel_a(ax[0],"Loop affinity $\\mathit{F}_c$"+KT); panel_b(ax[1],"$\\mathit{F}_c$ at first linear onset"+KT,"Lowest resolved $\\mathit{F}_c$"+KT)
c=ax[2]; c.axvspan(0,BD,ymax=.62,color=P['light'],alpha=.6,lw=0); dots(c)
c.plot(Fm(A,2),A,color=P['key'],label="Proved bound"); c.plot(Ff(A),A,color=P['contrast'],ls='--',lw=1,label="Sharp fronts, uniform $\\mathit{a}_B$"); c.plot([0,8],[0,8],color='black',ls=(0,(1,1)),lw=1.2,label="$\\Lambda$ = $\\mathit{F}_c$")
c.set(xlim=(1.4,7),ylim=(0,11),xticks=[2,3,4,5,6,7],yticks=[0,2,4,6,8,10],xlabel="Loop affinity $\\mathit{F}_c$"+KT,ylabel="Log contrast $\\Lambda$"); c.legend(loc="upper left",markerscale=3)
d=c.twinx(); d.set(ylim=(0,11)); d.set_yticks([np.log(2),np.log(10),np.log(100),np.log(1000)],["2","10","100","1000"]); d.set_ylabel("Contrast ratio"); d.spines['right'].set_visible(True); d.tick_params(right=True,labelright=True)
sjfig.label_panels(fig,ax)
# Shows: Finite-amplitude patterns and the bounds, all against the loop affinity: a subcritical branch with its fold; lowest resolved affinity of each branch against its first onset; contrast of half-waves with the proved limit. No pattern lies beyond the limits.
# Changed: onsets in the middle panel are now values on the finer grid, like the folds.
# Methods:
# 1. Stationary patterns of two-species networks with second-order autocatalysis were followed by arc-length continuation from the first mode that becomes unstable, on half its wavelength.
# 2. Folds were located by bisection and again on a grid with twice as many cells; two networks with an oscillatory first instability are left out.
# 3. Left: one reversible Brusselator; amplitude is the end-to-end difference of the activator divided by its uniform value.
# 4. Middle: lowest resolved affinity is the fold on the finer grid, or the onset if no state lies below it.
# 5. Right: all states with one species exchanged whose activator profile is monotonic.
# 6. Solid line: proved limit. Dashed: planar front at constant activity of the second species. Dotted: contrast equal to affinity.
fig.savefig("prl_fig2.pdf",dpi=600); print(sjfig.audit(fig,verbose=False)['text_overlaps']); fig.savefig("prl_fig2.png",dpi=200) if os.environ.get('CHECK_PNG') else None; plt.close(fig)
fig,ax=sjfig.figure("paper",width=178,aspect=0.40,ncols=2); panel_a(ax[0],"Loop affinity $\\Delta\\mathit{\\mu}$"+KT); panel_b(ax[1],"Drive at first linear onset"+KT,"Lowest resolved drive"+KT); sjfig.label_panels(fig,ax)
fig.savefig("review_fig2.pdf",dpi=600); fig.savefig("review_fig2.png",dpi=130) if os.environ.get('CHECK_PNG') else None; plt.close(fig)
fig,ax=sjfig.figure("paper",width=178,aspect=0.42,ncols=2)
for M_,co,ls in ((1.5,P['baseline'],(0,(1,1))),(2,P['key'],'-'),(3,P['contrast'],(0,(5,1.5))),(4,P['green'],(0,(5,1.5,1,1.5)))): ax[0].plot(Fm(A,M_),A,color=co,ls=ls,label=f"$\\mathit{{M}}$ = {M_:g}")
ax[0].plot([0,8],[0,8],color='black',lw=.8); ax[0].text(3.0,3.25,"$\\Lambda$ = $\\mathit{F}_c$",ha='right',va='bottom'); ax[0].set(xlim=(0,8),ylim=(0,8),xlabel="Loop affinity $\\mathit{F}_c$"+KT,ylabel="Largest log contrast $\\Lambda$"); ax[0].legend(loc="lower right")
b=ax[1]; dots(b); b.plot(Fm(A,2),A,color=P['key'],label="Proved limit"); A2=np.linspace(.05,7,60); b.plot([Fb(v) for v in A2],A2,color='black',ls=(0,(1,1)),lw=1.2,label="Fronts, both exchanged"); b.plot(Ff(A),A,color=P['contrast'],ls='--',lw=1,label="Fronts, uniform $\\mathit{a}_B$")
b.set(xlim=(2,7),ylim=(0,11),yticks=[0,2,4,6,8,10],xlabel="Loop affinity $\\mathit{F}_c$"+KT,ylabel="Log contrast $\\Lambda$"); b.legend(loc="upper left",markerscale=3); sjfig.label_panels(fig,ax)
fig.savefig("review_fig3.pdf",dpi=600); fig.savefig("review_fig3.png",dpi=130) if os.environ.get('CHECK_PNG') else None; plt.close(fig)
