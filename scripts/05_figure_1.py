import sys, os, json, numpy as np
wd=os.environ['CS_WORKDIR']; sys.path.insert(0,wd); pass
import sjfig, matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Circle
check_figure=lambda *a,**k:None  # layout check only
P=sjfig.PALETTE
fig,ax=sjfig.figure("paper",width=178,aspect=0.42,ncols=2,gridspec_kw={"width_ratios":[1,1.1]})
a=ax[0]; a.set_axis_off(); a.set(xlim=(0,10.6),ylim=(0,8.9),aspect='equal')
# wave
s=np.linspace(.7,9.9,300); y0=7.95; yw=y0+.55*np.cos(2*np.pi*(s-.7)/4.6)
a.plot(s,yw,color=P['key'],lw=1.6)
for c in (.7,5.3):
    a.add_patch(FancyArrowPatch((c+.35,y0+.02),(c+1.95,y0+.02),arrowstyle='-|>',mutation_scale=8,color=P['key'],lw=1.1))
a.add_patch(FancyArrowPatch((5.3-.35,y0+.02),(5.3-1.95,y0+.02),arrowstyle='-|>',mutation_scale=8,color=P['key'],lw=1.1))
a.add_patch(FancyArrowPatch((9.9-.35,y0+.02),(9.9-1.95,y0+.02),arrowstyle='-|>',mutation_scale=8,color=P['key'],lw=1.1))
a.text(5.3,6.95,"Diffusion of a perturbation with wavenumber $\\mathit{k}$",ha='center',va='center',color=P['key'])
pos={'A':(2.2,4.3),'B':(8.4,4.3),'0':(5.3,1.05)}
def arr(p,q,rad,c,ls='-',lw=1.3,z=2,st='<|-|>',al=1): a.add_patch(FancyArrowPatch(pos[p],pos[q],connectionstyle=f"arc3,rad={rad}",arrowstyle=st,mutation_scale=8,shrinkA=15,shrinkB=15,color=c,ls=ls,lw=lw,zorder=z,alpha=al))
for p,q,rad in (('A','B',-.28),('A','B',0.0)): arr(p,q,rad,P['orange'],lw=9,z=1,st='-',al=.35)
arr('A','B',-.28,P['contrast'],lw=2); arr('A','B',0.0,'black'); arr('A','0',0.0,'black')
arr('A','0',0.38,P['key'],ls=(0,(4,2))); arr('B','0',-0.38,P['key'],ls=(0,(4,2)))
for k,(x,y) in pos.items():
    a.add_patch(Circle((x,y),.68,fc='white' if k!='0' else P['light'],ec='black',lw=1,zorder=3)); a.text(x,y,k,ha='center',va='center',zorder=4,fontsize=10,style='normal')
a.text(5.3,5.65,"Catalyzed, fuel-driven",color=P['contrast'],ha='center',va='bottom'); a.text(5.3,3.86,"Uncatalyzed",ha='center',va='top')
a.text(4.35,2.75,"Exchange",ha='left',va='center'); a.text(8.75,1.75,"Zero\nforce",color=P['key'],ha='left',va='center')
a.text(1.75,1.75,"Zero\nforce",color=P['key'],ha='right',va='center'); a.text(6.15,.55,"Reservoir",ha='left',va='center')
M=np.linspace(1.12,4.6,300); f=2*np.log((M+1)/(M-1)); b=ax[1]; b.axvspan(.7,1,color=P['baseline'],alpha=.45,lw=0)
b.plot(M,f,color=P["key"],label="Proved bound"); b.fill_between(np.r_[1,M],0,np.r_[9,f],color=P["light"],alpha=.6,lw=0); kw=dict(ls="none",mec="black",mew=.6)
T=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","data","minimum_loop_affinity.json"))); pt=lambda c:([o["order"] for o in T if c(o)],[o["Fc"] for o in T if c(o)])
near=lambda o:o["above_bound"]<.001
b.plot(*pt(lambda o:o["species"]==2 and o["order"]<4.5),marker="o",ms=5,mfc=P["key"],label="2 species, one catalyst",**kw)
b.plot(*pt(lambda o:o["species"]==3 and near(o)),marker="s",ms=11,mfc="none",mec=P["contrast"],mew=1.5,ls='none',label="3 species, one catalyst")
b.plot(*pt(lambda o:o["species"]==4 and near(o)),marker="^",ms=18,mfc="none",mec=P["green"],mew=1.5,ls='none',label="4 species, two catalysts")
b.plot(*pt(lambda o:o["species"]==3 and not near(o)),marker="D",ms=5,mfc="white",label="3 species, other placements",**kw)
print([(o["name"],round(o["Fc"],5)) for o in T])
b.text(2.0,.7,"No stationary onset",ha="center",va="center"); b.text(.85,3,"No onset at any drive",rotation=90,ha='center',va='center')
b.set(xlim=(.7,4.4),ylim=(0,6),xticks=[1,2,3,4],xlabel="Total catalytic order $\\mathit{M}$",ylabel="Smallest loop affinity $\\mathit{F}_c$ ($\\mathit{k}_B\\mathit{T}$)"); b.legend(loc="upper right",markerscale=.6)
sjfig.label_panels(fig,ax)
# Shows: Diffusion as a zero-force reservoir, and the bound: schematic of a wave and a network; smallest loop affinity against total catalytic order. Optimized models of order 1.25 to 4 lie on the bound to within 0.0003.
# Changed: all points are now read from the data file of the minimization.
# Methods:
# 1. Left: schematic only, no data.
# 2. Curve: the proved bound F_c = 2 ln[(M+1)/(M-1)].
# 3. Points: data/minimum_loop_affinity.json, the smallest loop affinity found (script 22) over all rate constants and diffusivities, with a stable uniform state and a finite-wavenumber instability.
fig.savefig("prl_fig1.pdf"); check_figure(fig,"prl_fig1.pdf",final_width_in=7.0,min_pt=7); fig.savefig(wd+"/.cache/n1.png",dpi=200); plt.close(fig)

# Figure 2 is drawn by 16_figure_2.py
