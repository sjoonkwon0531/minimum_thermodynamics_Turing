"""Exact bounds on the net current fractions. See SI S3 following B18g."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sharp'))
from slope import p,b,v,s,e,z,g,I,Q
if not __debug__:raise RuntimeError('keep assertions')
j=p/2
d=b-v
L=b*(p-v)/g
r=j*s/(e-s)
u=b-j-r
w=v-r
direct=(j-d)/j
reservoir=d/j
assert min(u.l,w.l,r.l,j.l,(1-b).l,(1-v).l,(L-v).l,(L-b).l)>0
# Independent forward/backward ratios on both directed returns
def enclose(a,low,high):
    assert Q(low)<a.l<=a.u<Q(high)
def logbound(t):
    y=(t-1)/(t+1)
    assert 0<=y<1
    a=2*sum(y**(2*i+1)/(2*i+1) for i in range(28))
    return I(a,a+2*y**57/(57*(1-y*y)))
def logpoint(x):
    q=int(x*10**30)
    def f(t):
        n=0
        while t>2:t/=2;n+=1
        return n*logbound(Q(2))+logbound(t)
    return I(f(Q(q,10**30)).l,f(Q(q+1,10**30)).u)
def lg(x):return I(logpoint(x.l).l,logpoint(x.u).u)
a=(j+r)/r
t=w/u
f=(1-v)/(1-b)
h=(L-v)/(L-b)
enclose(1/z,'14.46780710358529','14.46780710358530')
enclose(j,'.63455948758648','.63455948758649')
enclose(d,'.17696892708863','.17696892708865')
enclose(direct,'.7211153082562','.7211153082563')
enclose(reservoir,'.2788846917437','.2788846917438')
enclose(lg(a*t),'3.19487475761386','3.19487475761387')
enclose(lg(a*f*h),'3.19487475761386','3.19487475761387')
q=j*lg(a)+(j-d)*lg(t)+d*(lg(f)+lg(h))
enclose(q,'2.02733808909444','2.02733808909445')
enclose(j*lg(e),'2.02733808909444','2.02733808909445')
for name,X in [('active',j),('parallel',j-d),('exchange',d),('direct fraction',direct),('exchange fraction',reservoir),('entropy rate per A turnover',q)]:
    print(name, int(10**12*X.l),int(10**12*X.u)+1,'units 1e-12')
