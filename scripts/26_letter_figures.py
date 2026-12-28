"""Make both final figures from the archived data with a local solve for Fig. 3a."""
import csv,json,sys,os
from pathlib import Path
from fractions import Fraction
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch,Circle
from matplotlib.ticker import MultipleLocator
import turing_branches as tb
data=Path(__file__).resolve().parent.parent/'data'
dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
dest.mkdir(parents=True,exist_ok=True)
os.environ.setdefault('SOURCE_DATE_EPOCH','1767225600')
mpl.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':7.5,'axes.labelsize':7.6,
 'axes.linewidth':.65,'axes.spines.right':False,'axes.spines.top':False,'xtick.labelsize':7,'ytick.labelsize':7,
 'xtick.major.width':.65,'ytick.major.width':.65,'xtick.major.size':2.7,'ytick.major.size':2.7,
 'xtick.major.pad':2,'ytick.major.pad':2,'legend.frameon':False,'legend.fontsize':6.9,'legend.handlelength':1.5,
 'legend.handletextpad':.5,'legend.borderaxespad':.25,'legend.borderpad':.1,'legend.labelspacing':.33})
blue,orange,green,ink,shade,light='#114D80','#BA490C','#007762','#202226','#E3EAF0','#77B7D2'
def write(fig,n):
    fig.savefig(dest/('prl_fig%d.pdf'%n),dpi=600,metadata={'CreationDate':None})
    if os.environ.get('CHECK_PNG'):fig.savefig(dest/('prl_fig%d.png'%n),dpi=190)
    plt.close(fig)
def panels(f,X):
    for s,x in zip('abc',X):f.text(x,.977,'('+s+')',ha='left',va='top',weight='bold',fontsize=8.4)
fig=plt.figure(figsize=(178/25.4,54/25.4))
panels(fig,[.01,.310,.676])
a=fig.add_axes([.007,.03,.275,.90]);a.axis('off');a.set(xlim=(0,10),ylim=(0,10),aspect='equal')
pos={'A':(1.75,6.4),'B':(8.25,6.4),'0':(5.,1.55)}
def edge(u,v,rad,col,style='-',bg=False):
    a.add_patch(FancyArrowPatch(pos[u],pos[v],arrowstyle='-' if bg else '<|-|>',connectionstyle='arc3,rad='+str(rad),color=col,ls=style,lw=7 if bg else 1.15,mutation_scale=7.8,shrinkA=11,shrinkB=11,zorder=0 if bg else 1))
for rad in [-.32,.12]:edge('A','B',rad,'#F8E6CE',bg=True)
edge('A','B',-.32,orange);edge('A','B',.12,ink);edge('A','0',0,ink)
edge('A','0',.47,blue,(0,(3,2)));edge('B','0',-.47,blue,(0,(3,2)))
for k,(x,y) in pos.items():
    a.add_patch(Circle((x,y),.72,fc='white' if k!='0' else shade,ec=ink,lw=.9))
    a.text(x,y,k,ha='center',va='center',size=8.6)
def label(x,y,s,c=ink):a.text(x,y,s,ha='center',va='center',color=c,size=7.1)
label(5,8.30,'Fuel + catalysis',orange);label(5,5.29,'Passive route')
label(4.94,3.74,'Exchange');label(5,.34,'Reservoir')
label(1.14,1.78,'Diffusion',blue);label(8.82,1.78,'Diffusion',blue)
b=fig.add_axes([.357,.217,.285,.687])
c=fig.add_axes([.731,.217,.252,.586])
T=json.loads((data/'minimum_loop_affinity.json').read_text())
M=np.linspace(1.001,5.3,1400);F=2*np.log((M+1)/(M-1))
b.fill_between(M,0,F,color=shade,lw=0);b.axvspan(.55,1.002,color=shade,lw=0)
b.plot(M,F,c=blue,lw=1.4)
for n,mk,size,col in [(4,'^',9.5,green),(3,'s',6.1,orange),(2,'o',3.5,blue)]:
    V=[(o['order'],o['Fc']) for o in T if o['species']==n]
    b.plot(*zip(*V),ls='',marker=mk,ms=size,mew=1,mec=col,mfc='none' if n>2 else col,label=f'{n} species')
b.set(xlim=(.55,5.3),ylim=(0,6.12),xticks=range(1,6),yticks=[0,2,4,6],xlabel='Total order $M$',ylabel='Loop affinity $F_{\\mathrm{c}}$')
h,l=b.get_legend_handles_labels();b.legend(h[::-1],l[::-1],loc='upper right',markerscale=.85)
b.text(2.05,.53,'Excluded',ha='center',color=ink,size=7)
x=np.linspace(0,.999,800);z=2*np.log((3+x)/(1-x))
c.fill_between(x,0,z,color=shade,lw=0);c.plot(x,z,c=blue,lw=1.45,label='Box limit')
for xmax,law,ls,col,label in [(np.sqrt(2)-1,lambda u:(1+u)**2,':',ink,'Bulk bound'),
                              ((np.sqrt(2)-1)/2,lambda u:(1+2*u)**2,'--',green,'Family (A3)')]:
    u=np.linspace(0,xmax*.99999,800);q=law(u)
    c.plot(u,2*np.log((2+q)/(2-q)),lw=1.18,color=col,ls=ls,label=label)
sample=list(csv.DictReader((data/'fixed_chi.csv').open()))
r=np.array([[float(Fraction(o[k])) for k in ['chi','r']] for o in sample])
c.plot(r[:,0],2*np.log(r[:,1]),'o',mfc='white',mec=orange,ms=4,mew=1.05,label='Box examples')
c.set(xlim=(0,1),ylim=(0,8.2),xticks=[0,.25,.5,.75,1],xticklabels=['0','0.25','0.5','0.75','1'],yticks=[0,2,4,6,8],xlabel=r'$\chi=k^2\ell^2$',ylabel=r'Loop affinity $F_{\mathrm{c}}$')
c.legend(loc='lower center',bbox_to_anchor=(.51,1.00),fontsize=6.5,ncol=2,columnspacing=.8,handlelength=1.35,frameon=True,framealpha=1,edgecolor='none',facecolor='white')
c.text(.64,1.19,'Excluded',ha='center',size=7)
write(fig,1)
B=[b for b in csv.DictReader((data/'branches_first_mode.csv').open()) if b['lowest_point'] in ('fold','onset')]
g=np.array([int(b['exchanged_both']) for b in B]);on=np.array([float(b['Fc_onset_fine']) for b in B]);lo=np.array([float(b['Fc_fold_fine'] or b['Fc_onset_fine']) for b in B])
S=np.load(data/'branch_states_first_mode.npy',allow_pickle=False)
q=S[(S[:,0]==0)&(S[:,4]<=1e-9)&(S[:,2]>.02)]
par=json.loads((data/'branch_parameters.json').read_text());p=('one',*par['one'][1430]);o=tb.work(p,13.,96,ends=True,dsmax=.05)
T=np.r_[o['T_on'],o['path'][:,0]];am=np.r_[0,o['path'][:,6]/p[4]];f=o['folds'][0];i=int(np.argmin(T))
T=np.insert(T,i,f[0]);am=np.insert(am,i,o['fold_amp'][0]/p[4])
print('Fig. 3a onset, fold, refined fold',T[0],f[0],f[1])
print('Fig. 3b in window',sum(on<9),'of',len(B),'Fig. 3c in window',sum(q[:,3]<=7),'of',len(q))
assert (len(B),sum(on<9),len(q),sum(q[:,3]<=7))==(2901,2879,25160,23858)
fig=plt.figure(figsize=(178/25.4,56/25.4));panels(fig,[.019,.331,.641])
a=fig.add_axes([.083,.218,.22,.69]);b=fig.add_axes([.393,.218,.222,.69]);c=fig.add_axes([.694,.218,.232,.69])
bound=2*np.log(3);k=np.argmin(T);mx=am.max()
a.axvspan(1.5,bound,color=shade,lw=0)
a.plot(T[:k+1],am[:k+1],color=blue,ls='--',lw=1.3,label='Before fold')
a.plot(T[k:],am[k:],color=blue,lw=1.45,label='After fold')
a.plot(T[k],am[k],'o',color=orange,ms=4.2,label='Fold')
a.plot(T[0],0,'o',mfc='white',mec=ink,ms=4.2,label='Onset')
a.set(xlim=(1.5,3.21),ylim=(-.06*mx,1.8*mx),xticks=[1.5,2,2.5,3],xlabel=r'Loop affinity $F_{\mathrm{c}}$',ylabel='Relative amplitude')
a.legend(loc='upper left',ncol=1)
b.axhspan(1.5,bound,color=shade,lw=0);b.plot([2,9],[2,9],color=ink,lw=.7,ls='--',zorder=3)
for j,col,mark,lab in [(0,blue,'o','One exchanged'),(1,orange,'s','Both exchanged')]:
    w=(on<9)&(g==j);b.plot(on[w],lo[w],mark,ms=1.65,mew=0,color=col,label=lab,rasterized=True)
b.set(xlim=(2,9),ylim=(1.5,10.15),xticks=[2,4,6,8],yticks=[2,4,6,8,10],xlabel=r'$F_{\mathrm{c}}$ at linear onset',ylabel=r'Lowest resolved $F_{\mathrm{c}}$')
b.legend(loc='upper left',markerscale=2)
A=np.linspace(1e-5,7,800);E=np.exp(A);U=(1+E)/2
c.axvspan(1.4,bound,color=shade,lw=0)
w=q[:,3]<=7
c.plot(q[w,3],q[w,2],'o',ms=1.25,mew=0,color=light,rasterized=True,label='Half-waves')
c.plot(2*np.log(1+2*np.cosh(A/2)),A,color=blue,lw=1.4,label='Bound')
c.plot(np.log((1+U+E)*(1+1/U+1/E)),A,color=orange,ls='--',lw=1,label='Sharp front')
c.plot(A,A,color=ink,ls=':',lw=1)
c.set(xlim=(1.4,7),ylim=(0,10),xticks=[2,3,4,5,6,7],yticks=[0,2,4,6,8,10],xlabel=r'Loop affinity $F_{\mathrm{c}}$',ylabel=r'Log contrast $\Lambda$')
c.legend(loc='upper left',markerscale=3)
d=c.twinx();d.set(ylim=(0,10));d.set_yticks(np.log([2,10,100,1000]),['2','10','100','1000']);d.set_ylabel('Contrast ratio',labelpad=1);d.spines['right'].set_visible(True)
write(fig,3)
