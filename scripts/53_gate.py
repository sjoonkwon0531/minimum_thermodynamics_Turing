"""From signed, channel-selective reversal brackets to an affinity interval.
This is a conditional data checker. It cannot establish experimental design,
graph completeness or selectivity. For a new CSV use --input FILE on the
four-channel topology specified in the paper, including all split A outlets.
"""
from pathlib import Path
import csv,sys
from fractions import Fraction as F
from importlib import import_module
log=import_module('34_frontier')
fields='id role low high positive_lower negative_upper'.split()
def interval(rows):
    assert all(str(t['id']).strip() for t in rows)
    assert len(set(t['id'] for t in rows))==len(rows)
    bins={k:[] for k in ['conversion','passive','outlet','inlet']}
    for t in rows:
        a,b=map(F,[t['low'],t['high']])
        assert 0<a<b and F(t['positive_lower'])>0>F(t['negative_upper'])
        bins[t['role']].append((a,b))
    assert [len(bins[k]) for k in ['conversion','passive','inlet']]==[1,1,1]
    assert bins['outlet']
    c,d=bins['conversion'][0];p,q=bins['passive'][0];i,j=bins['inlet'][0]
    s=[(c/q,d/p)]+[(c*a*i,d*b*j) for a,b in bins['outlet']]
    lo=max(max(1,a,1/b) for a,b in s)
    hi=max(max(b,1/a) for a,b in s)
    return lo,hi
def display(rows):
    l,h=interval(rows)
    return log.fmt(log.log_interval(l)[0],7),log.fmt(log.log_interval(h)[1],7,True)
def synthetic(dest):
    L=F(340207,289000)
    paths=[('conversion',F('.810'),F('.175')),('passive',F('.107'),F('.565')),
           ('inlet',L-F('.74'),L-F('.917'))]
    examples=[]
    for D in [1,2,10,1000]:
        f,r=F('.26'),F('.083')
        group=[(f,r)] if D==1 else [(f/2,r/(2*D)),(f/2,r-r/(2*D))]
        assert sum(a for a,b in group)==f and sum(b for a,b in group)==r
        graph=paths+[('outlet',a,b) for a,b in group]
        for width in [F(1,100),F(1,10000),F(1,10**7)]:
            rows=[]
            for k,(role,p,q) in enumerate(graph):
                # Synthetic unit gate, at activity a_s=1 except when s=0 (also 1).
                # For an outlet vary a_s with a_t=1. Other edges use a_t/a_s.
                low=p/q*(1-width);high=p/q*(1+width)
                def response(y):
                    a,b=(1/y,F(1)) if role=='outlet' else (F(1),y)
                    g=b*b if role=='conversion' else F(1)
                    return g*(p*a-q*b)
                # Half of the observed magnitude is reserved for hypothetical errors.
                row=dict(zip(fields,[str(k),role,low,high,response(low)/2,response(high)/2]))
                rows.append(row)
            low,high=interval(rows)
            assert low<=max(F(18306,749),D*F(532173564,21843857))<=high
            print('synthetic',D,width,*display(rows))
            for t in rows:examples.append(dict(t,split=D,width=width))
            if D==1 and width==F(1,100):
                with (dest/'gate_example.csv').open('w',newline='') as f0:
                    w=csv.DictWriter(f0,fieldnames=fields);w.writeheader();w.writerows(rows)
                try:interval(rows[:-1]+[dict(rows[-1],positive_lower='0')])
                except AssertionError:pass
                else:raise ValueError('sign control failed')
    with (dest/'gate_synthetic.csv').open('w',newline='') as out:
        w=csv.DictWriter(out,fieldnames=['split','width']+fields);w.writeheader();w.writerows(examples)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    if sys.argv[1]=='--input':
        with open(sys.argv[2]) as f:print('conditional affinity interval',*display(list(csv.DictReader(f))))
    else:synthetic(Path(sys.argv[1]))
