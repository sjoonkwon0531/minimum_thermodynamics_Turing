"""Exact closed 98 percent interval. See B18j."""
from envelope import base,splits,Q,dom,np,low,high
if not __debug__:raise RuntimeError('enable assertions')
X=list(map(Q,'0.0714946506735257363696987910946294612746531338359 0.922215469631479052114178535018478304950344696792 0.761989492578053724812193954650518484876081288807'.split()))
lo=Q('24.975895628249499452332585')
hi=lo+Q(1,10**24)
t=Q(1,10**8)
core=[(y-t,y+t) for y in X]
def exclude(h,leave):
    num,den=h.numerator,h.denominator
    w=base[...,2]*(num-den)-25*(den*base[...,0]+num*base[...,1])
    stk=[(w,0,[(Q(i,100),Q(j,100)) for i,j in dom])]
    n=dep=local=0
    while stk:
        w,k,box=stk.pop();n+=1;dep=max(dep,k)
        (l,r),(bl,bh),(vl,vh)=box
        if bh-vl<Q(1,20) or r*(1-vl)<=Q(1,100):continue
        if leave and all(lo<=aa and bb<=hi for (lo,hi),(aa,bb) in zip(core,box)):
            local+=1;continue
        if min(w.flat)>0:continue
        if k>230 or n>400000:raise ArithmeticError(('unresolved',k,n,box))
        j=[1,2,0][k%3]
        x,y=box[j];mid=(x+y)/2
        for a,sub in zip(splits[j],[(x,mid),(mid,y)]):
            stk.append((np.moveaxis(np.tensordot(a,w,axes=(1,j)),0,j),k+1,box[:j]+[sub]+box[j+1:]))
    print('98% cap',h,'nodes',n,'depth',dep,'core',local)
exclude(lo,False)
exclude(hi,True)
(l,u),(bl,bu),(vl,vu)=core
pl,pu=Q(6,5)+l,Q(6,5)+u
gl,gu=(l+Q(1,10))**2/u,(u+Q(1,10))**2/l
ll,lu=bl*(pl-vu)/gu,bu*(pu-vl)/gl
assert Q('.04')<l<u<Q('.10') and Q('.49')<vl<vu<bl<bu<Q('.97') and bl>Q('.82') and bl-vu>Q('.05') and ll>bu and ll>pu-1
sl=(1-vu)*(ll-vu)/((1-bl)*(lu-bl))
su=(1-vl)*(lu-vl)/((1-bu)*(ll-bu))
assert 1<sl<su<lo
kl,ku=bl-vu/sl,bu-vl/su
jl,ju=(lo-su)*kl/(lo-1),(hi-sl)*ku/(hi-1)
ru=ju*su/(lo-su)
assert 2*kl>pu+(bu-vl)/25 and 2*jl>pu and 2*ju-pl<bl-vu and ru<vl and ju+ru<bl
z,b,v=X
p=Q(6,5)+z;g=(z+Q(1,10))**2/z
L=b*(p-v)/g; S=(1-v)*(L-v)/((1-b)*(L-b))
k=b-v/S;j=(hi-S)*k/(hi-1); r=j*S/(hi-S)
eta=(2*j-p)/(b-v)
f,w=b-j-r,v-r
assert min(r,j,f,w,L-b,L-v,1-b,1-v)>0 and L>p-1
assert (j+r)*w==hi*r*f and (j+r)*S==hi*r and S*f==w
assert (2-eta)*j-eta*(f-w)==p and Q(1,25)<eta<1
assert lo<(2*S*k-p-(b-v)/25)/(2*k-p-(b-v)/25)<hi
print('explicit strict counterexample at upper endpoint. eta - .04 =',float(eta-Q(1,25)))
def lg(t):
    y=(t-1)/(t+1)
    assert 0<=y<1
    a=2*sum(y**(2*i+1)/(2*i+1) for i in range(36))
    return a,a+2*y**73/(73*(1-y*y))
def log(t,i):return 4*lg(Q(2))[i]+lg(t/16)[i]
assert Q('3.217911184882598200160082')<log(lo,0)<log(hi,1)<Q('3.217911184882598200160083')
assert Q('88.35')<(log(lo,0)-log(high,1))/(log(Q('4.941')**2,1)-log(low,0))<Q('88.36')
assert Q('3.22685')<log(Q('5.02')**2,0)<log(Q('5.02')**2,1)<Q('3.22687')
assert Q('.049')<Q('.07115')*(Q('5.01')**2-high)
print('log bounds, extension and 98% threshold certified')
