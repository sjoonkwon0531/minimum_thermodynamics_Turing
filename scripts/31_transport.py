"""Two-species bulk and transport comparison. No fit to a biological mechanism."""
from pathlib import Path
import sys,csv
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from bulk import bound,ceiling
dest=Path(sys.argv[1]);root=Path(__file__).resolve().parents[1]
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8.0,'axes.spines.top':False,'axes.spines.right':False,
    'axes.linewidth':.65,'legend.frameon':False,'legend.fontsize':7.2,'xtick.labelsize':7.4,'ytick.labelsize':7.4})
blue,red,green,ink='#164F7C','#AA4406','#007762','#222629'
fig,(a,b)=plt.subplots(1,2,figsize=(6.4,2.45))
fig.subplots_adjust(left=.083,right=.983,bottom=.202,top=.863,wspace=.34)
a.set_title('(a)   All catalytic orders',loc='left',fontweight='bold',fontsize=9)
b.set_title('(b)   Total order two',loc='left',fontweight='bold',fontsize=9)
x=np.linspace(.0001,3.2,600)
a.plot(x,[bound(v)-1-2*v for v in x],color=blue,lw=1.7)
a.plot(x[x<1.08],x[x<1.08]**2,ls=':',lw=1.2,color=red)
for v in [(np.sqrt(5)-1)/2, np.sqrt(2)+1]:
    a.axvline(v,lw=.8,color='.55',ls='--')
a.set(xlim=(0,3.2),ylim=(0,1.1),xlabel=r'Scaled wavenumber $\chi$',ylabel=r'Optimal excess over $1+2\chi$')
a.text(.09,.58,r'$\chi^2$',color=red)
a.text(1.49,.36,'Interior\nminimum',ha='center',color=ink)
a.text(2.8,.70,'Unit\nlimit',ha='center',color=ink)
r=np.geomspace(1,65,500);y=np.array([ceiling(k) for k in r])
b.fill_between(r,y,.51,color='#e5ebef')
b.plot(r,y,lw=1.7,color=blue)
b.set(xlim=(1,65),ylim=(0,.51),xscale='log',xlabel=r'Cap $R$ on the turnover-normalized ratio',ylabel=r'Scaled wavenumber $\chi$')
b.set_xticks([1,2,4,8,16,32,60],labels=['1','2','4','8','16','32','60'])
b.axvline(3+2*np.sqrt(2),ymin=.42,color='.45',ls=':',lw=.9)
b.text(7,.447,'Excluded',color=ink)
b.plot([2,60],[.1,.1],lw=1.2,color=green)
r0=[float(z['R']) for z in csv.DictReader((root/'data/transport.csv').open())]
b.scatter(r0,[.1]*4,s=20,facecolor='white',edgecolor=green,zorder=10)
b.text(3.12,.142,'Finite-drive examples',color=green,fontsize=7.5)
fig.savefig(dest/'bulk.pdf',metadata={'CreationDate':None})
if '--png' in sys.argv:fig.savefig(dest/'bulk.png',dpi=180)
