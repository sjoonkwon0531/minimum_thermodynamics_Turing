from pathlib import Path
import sys,csv
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
d=Path(sys.argv[1])
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8.3,'axes.spines.top':False,'axes.spines.right':False,
    'axes.linewidth':.65,'legend.frameon':False,'legend.fontsize':7.5,'xtick.labelsize':7.6,'ytick.labelsize':7.6})
blue,orange,green,ink='#164F7C','#AA4406','#007762','#222629'
fig,(a,b)=plt.subplots(1,2,figsize=(6.35,2.53))
fig.subplots_adjust(left=.076,right=.987,bottom=.21,top=.855,wspace=.325)
def load(n):
    with (d/n).open() as f:return list(csv.DictReader(f))
def arr(rows,k):return np.array([float(r[k]) for r in rows])
rows=load('brackets.csv')
x=arr(rows,'chi')
a.set_title('(a)   Feasible and excluded costs',loc='left',fontweight='bold',fontsize=9)
a.scatter(x,arr(rows,'feasible_upper'),s=18,facecolor='white',edgecolor=green,label='Triangle witness')
a.scatter(x,arr(rows,'B10a_lower'),s=18,marker='_',color=orange,label='Lower bound (B10a)')
a.set(xlim=(0,.43),ylim=(0,18),xticks=[0,.1,.2,.3,.4],xlabel=r'Scaled wavenumber $\chi$',ylabel=r'Cycle affinity $F_{\mathrm{c}}$')
a.legend(loc='upper left',handlelength=1.4)
rows=load('frontier.csv')
x=arr(rows,'chi')
s=-np.log10(1-2*x-x*x)
v=np.linspace(1.9,9.8)
z=(np.sqrt(2)-1)**2
b.set_title('(b)   Minimum near the cutoff',loc='left',fontweight='bold',fontsize=9)
b.scatter(s,arr(rows,'F_lower'),facecolor='white',edgecolor=blue,s=19,label='Certified minimum',zorder=4)
b.plot(v,np.log(108*z*(2+z))+3*np.log(10)*v,color=blue,lw=1.3,label='Three-step limit')
b.plot(v,2*np.log((4-10**(-v))/10**(-v)),color=orange,ls='--',lw=1.3,label='Inverted (B3)')
b.set(xlim=(1.6,10),ylim=(0,76),xlabel=r'Decades to cutoff $-\log_{10}\epsilon$',ylabel=r'Minimum affinity $F_{\min}$')
b.legend(loc='upper left',handlelength=1.5,borderpad=.1)
fig.savefig(d/'cost.pdf',metadata={'CreationDate':None})
from fractions import Fraction
from matplotlib.patches import FancyArrowPatch, Circle
mpl.rcParams.update({'font.size':7.4,'axes.labelsize':7.6,'xtick.labelsize':7,'ytick.labelsize':7,
                     'xtick.major.size':2.4,'ytick.major.size':2.4,'xtick.major.pad':2,'ytick.major.pad':2})
fig=plt.figure(figsize=(178/25.4,56/25.4))
a=fig.add_axes([.072,.225,.236,.595])
b=fig.add_axes([.402,.225,.246,.595])
c=fig.add_axes([.683,.043,.307,.81])
for x0,text in zip([.004,.347,.688],['(a)  Two transport thresholds','(b)  Approaching the cutoff','(c)  Net currents at $\\chi=0.1$']):
    fig.text(x0,.952,text,va='top',ha='left',fontweight='bold',fontsize=7.7)
rc=3+2*np.sqrt(2)
rd=14.467807103585294
v=np.r_[np.linspace(1,rc,301),16]
a.plot(v,(1-1/v)/2*np.where(v<=rc,1,0)+np.where(v>rc,np.sqrt(2)-1,0),lw=1.35,color=blue)
a.fill_between(v,0,np.minimum((1-1/v)/2,np.sqrt(2)-1),color='#e7eef4',lw=0)
a.vlines(rc,0,np.sqrt(2)-1,lw=.75,ls=':',color=blue)
a.plot(rc,np.sqrt(2)-1,'o',ms=3.6,color=blue)
a.text(6.6,.345,'Cutoff saturates',color=blue,fontsize=6.8)
a.text(6.6,.292,'5.828',color=blue,fontsize=7.1,fontweight='bold')
a.hlines(.1,1.25,rd,ls='--',lw=.75,color=orange)
a.plot(rd,.1,'D',ms=3.5,color=orange)
a.text(13.95,.185,'Least drive',color=orange,ha='right',fontsize=6.8)
a.text(13.95,.122,'14.468',color=orange,ha='right',fontsize=7.1,fontweight='bold')
a.set(xticks=[1,4,8,12,16],yticks=[0,.1,.2,.3,.4],xlim=(1,16),ylim=(0,.458),xlabel=r'Transport cap $R_{\max}$',ylabel=r'Scaled mode $\chi$')
cdata=load('caplimit.csv')
cdata=[r for r in cdata if r['cap']=='2' and int(r['bits'])<=30]
gap=np.array([float(Fraction(r['delta'])) for r in cdata])
y1=np.log([float(r['expF_delta2']) for r in cdata])-2*np.log(gap)
w=np.linspace(1.8,10.1)
b.plot(w,np.log(108*z*(2+z)/(2**1.5))+3*np.log(10)*w,color=blue,lw=1.25)
b.plot(w,np.log(25)+2*np.log(10)*w,color=orange,lw=1.25,ls='--')
b.scatter(-np.log10(2*(np.sqrt(2)-1-x)),arr(rows,'F_lower'),facecolor='white',edgecolor=blue,s=11,zorder=4)
b.scatter(-np.log10(gap),y1,marker='s',s=9,facecolor='white',edgecolor=orange,zorder=4)
b.text(1.6,61,r'$R_{\max}\geq 3+2\sqrt{2}$',color=blue,fontsize=7.0)
b.text(1.6,51,r'$3\,\ln 10$ per decade',color=blue,fontsize=6.8)
b.text(10.3,21,r'$R_{\max}=2$',color=orange,fontsize=7,ha='right')
b.text(10.3,11,r'$2\,\ln 10$ per decade',color=orange,fontsize=6.8,ha='right')
b.set(xlim=(1.5,10.5),ylim=(0,76),yticks=[0,20,40,60],xticks=[2,4,6,8,10],xlabel=r'$-\log_{10}[2(\chi_{\max}-\chi)]$',ylabel=r'Cycle affinity $F_{\rm c}$')
c.set(xlim=(0,1),ylim=(0,1));c.axis('off')
def arrow(a,b,col,r,width):
 c.add_patch(FancyArrowPatch(a,b,arrowstyle='-|>',mutation_scale=9,linewidth=width,color=col,connectionstyle=f'arc3,rad={r}',shrinkA=11,shrinkB=11))
B=(.17,.668);A=(.83,.668);O=(.50,.252)
arrow(B,A,orange,-.37,1.85);arrow(A,B,green,-.255,1.35)
arrow(A,O,blue,0,1.1);arrow(O,B,blue,0,1.1)
for (xx,yy),label in [(A,'A'),(B,'B'),(O,'0')]:
 c.add_patch(Circle((xx,yy),.065,facecolor='white',edgecolor=ink,lw=.8))
 c.text(xx,yy,label,ha='center',va='center',fontsize=8.0)
def note(y,s,col):
 c.text(.5,y,s,ha='center',va='center',color=col,fontsize=7.3)
note(.918,'Active conversion',orange)
note(.663,'72.1% direct',green)
note(.078,'27.9% via reservoirs',blue)
fig.savefig(d/'cost_letter.pdf',metadata={'CreationDate':None})
