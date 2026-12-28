"""Paired nonidentifiability controls and plot of an external observable."""
from pathlib import Path
from fractions import Fraction as Q
import sys,csv
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
def run(data,d):
    with (data/'frontier.csv').open() as f: exact=list(csv.DictReader(f))
    out=[]
    for point in exact:
        x,h,r=[Q(point[t]) for t in ['chi','trial_h_rational','trial_r_rational']]
        z=1-2*x-h
        A=2*(1-r)/(2-h)
        B=(2-3*r)/(A*(1-h+x*x/z))
        f=A-r;g=A-1
        c=(B-r)/(r*(B-1))
        for factor in (2,10,100,10000,10**8):
            p=Q(1,2)
            q=p/factor
            e1,e2=c*f*p/(g*q),c*f*(1-p)/(g*(1-q))
            assert f*p+f*(1-p)==f and g*q+g*(1-q)==g
            assert max(e1,e2,1/e1,1/e2)==c*f/g*factor
            out.append([point['chi'],factor,float(np.log(factor)),float(c*f/g)])
    with (d/'hidden.csv').open('w',newline='') as o:
        w=csv.writer(o);w.writerow('chi exp_increment deltaF base_expF'.split());w.writerows(out)
    print('exact passive splits',len(out))
    with (data/'movie.csv').open() as f:
        rows=[q for q in csv.DictReader(f) if q['movie']=='1']
    mpl.rcParams.update({'pdf.fonttype':42,'font.size':8.2,'axes.spines.top':False,'axes.spines.right':False,'axes.linewidth':.65,'legend.frameon':False,'legend.fontsize':7.1,'xtick.labelsize':7.2,'ytick.labelsize':7.2})
    fig,(a,b)=plt.subplots(1,2,figsize=(6.3,2.3))
    fig.subplots_adjust(left=.08,right=.984,bottom=.21,top=.85,wspace=.32)
    a.set_title('(a)   Spatial order in Movie 1',loc='left',fontweight='bold',fontsize=9)
    b.set_title('(b)   Hidden exchange bias',loc='left',fontweight='bold',fontsize=9)
    for l,r in [(.08,.18),(.45,.63),(.86,.96)]:a.axvspan(l,r,color='#e4eaee')
    for sz,col in [(448,'#c56125'),(544,'#124c78')]:
        t=[r for r in rows if int(r['side_px'])==sz]
        a.plot([float(r['fraction']) for r in t],[float(r['band_fraction']) for r in t],color=col,lw=1,label=f'{sz} px')
    a.set(xlabel='Fraction of movie',ylabel='Band power fraction',ylim=(0,1.05),xlim=(0,1))
    a.legend(loc='lower center',ncol=2)
    delta=np.linspace(0,8,180)
    b.plot(delta,delta*np.log(10),color='#124c78',label='Channel-resolved')
    b.plot(delta,delta*0,color='#c56125',label='Aggregated')
    b.set(xlabel=r'$\log_{10}$ bias multiplier',ylabel='Affinity increment',xlim=(0,8),ylim=(-.9,20))
    b.legend(loc='upper left')
    fig.savefig(d/'signals.pdf',metadata={'CreationDate':None})
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(Path(__file__).resolve().parents[1]/'data',Path(sys.argv[1]))
