"""Rigorous enclosure and endpoint optimality. Point coordinates are candidate rationals only."""
from envelope import run,Q,low,high
from pathlib import Path
if not __debug__:raise RuntimeError('enable assertions')
def check(h,X,C):
    z,b,v=X
    p=Q(6,5)+z; g=(z+Q(1,10))**2/z
    L=b*(p-v)/g
    S=(1-v)*(L-v)/((1-b)*(L-b))
    j=(h-S)*(b-v/S)/(h-1)
    r=j*S/(h-S)
    eta=(2*j-p)/(b-v)
    cf,cr=j+r,r
    pf,pr=b-cf,v-r
    assert min(cf,cr,pf,pr,1-b,1-v,L-b,L-v)>0
    assert cf*pr==h*cr*pf and cf*S==h*cr and pf*S==pr
    assert (2-eta)*(cf-cr)-eta*(pf-pr)==p and p-1<L and j>p/2
    assert b*(p-v)/L==g and 0<eta<1
    N=10**24
    a,bound=Q(int(C*N),N),Q(int(C*N)+1,N)
    assert a<eta/(h-low)<eta/(h-high)<bound
    print('sharp bracket',int(C*N),'to',int(C*N)+1,'units 1e-24 at E cap',h,flush=True)
    # Interval proof over the closed core. Every choice yields a real contact at this cap.
    t=Q(1,10**8)
    core=[(y-t,y+t) for y in X]
    (l,u),(bl,bu),(vl,vu)=core
    pl,pu=Q(6,5)+l,Q(6,5)+u
    gl,gu=(l+Q(1,10))**2/u,(u+Q(1,10))**2/l
    ll,lu=bl*(pl-vu)/gu,bu*(pu-vl)/gl
    assert 0<l<u<1 and 0<vl<vu<bl<bu<1 and ll>bu and ll>pu-1
    sl=(1-vu)*(ll-vu)/((1-bl)*(lu-bl))
    su=(1-vl)*(lu-vl)/((1-bu)*(ll-bu))
    assert 1<sl<su<h
    kl,ku=bl-vu/sl,bu-vl/su
    jl,ju=(h-su)*kl/(h-1),(h-sl)*ku/(h-1)
    ru=ju*su/(h-su)
    assert kl>0 and 2*jl>pu and 2*ju-pl<bl-vu and ru<vl and ju+ru<bl
    # derivative of N(E)/W - C (E-1)(E-e) is positive throughout at every C<=bound
    assert 2*kl-pu>bound*(bu-vl)*(2*h-low-1)
    print('lower control and closed core passed. eta',float(eta),flush=True)
    run(h,bound)
    run(h,a,core)
if __name__=='__main__':
    for line in Path(__file__).with_name('points.txt').read_text().splitlines():
        H,z,b,v,C=map(Q,line.split())
        check(H*H,(z,b,v),C)
