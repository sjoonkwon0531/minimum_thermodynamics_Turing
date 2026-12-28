"""Integer interval exclusion at x=1/10. Separate boxes excluded directly from those admitting projection.
All nonnegative products, ratios and roots in bounds are directed outwards.
"""
from math import isqrt
from fractions import Fraction as F

D=10**12
HLO=4940355928000
HHI=4940356000000
def up(a,b):return (a+b-1)//b
def reject(h,box):
    # Return 1 for exclusion, 2 for local analytical projection, 0 to subdivide.
    l,r,b,B,v,V=box
    p=6*D//5+l
    tau=up((h-D)*D,h+D)
    d=2*tau-p
    if d<0:return True
    zz=max(l,min(D//10,r))
    g=(zz+D//10)**2//zz
    L=max(b,v)
    def par(f,w):
        root=up(h*(isqrt(f*D)+1),D)-isqrt(w*D)
        return min(tau,up(max(0,root)**2*D,h*h-D*D))
    c1=par(B,v);c2=par(V,b);a1=par(D-v,D-B);a2=par(D-b,D-V)
    def joint(upper,lo,hi,ex,f,w):
        if lo<=hi:return tau
        C=(lo if ex else D-hi)*(lo-hi)//(upper-lo)
        if not ex and f<D:
            a=D+C-w; m=D-f
            if w*h*h*m*m<f*a*a*D*D and (D+C)*h*h*m*m>D**3*a*a:
                return up((h*h*m-D*D*a)*(f*a-w*m),(h*h-D*D)*a*m)
        return min(tau,up(max(0,h-isqrt((D+C)*D))**2*D,h*h-D*D))
    # Under the local hypotheses the Bernstein polynomial excludes the box.
    # Every constant on the rhs is rounded outward at scale D.
    def local(U,J):
        if not (l>=5*D//100 and r<=9*D//100 and b>=88*D//100 and B<=95*D//100 and
                v>=65*D//100 and V<=82*D//100 and b>V and 2*max(J,c2)<p):return False
        G=max(up((i+D//10)**2,i) for i in (l,r))
        if b*b<G*D:return False
        # L0-b = b*((P-V)/g - 1).
        d0=b*(p-V-G)//G
        if d0<=0:return False
        d1=up(B*(6*D//5+r-v-g),g)
        s0=(D-V)*(d1+b-V)*D//((D-b)*d1)
        s1=up((D-v)*(d0+B-v)*D,(D-B)*d0)
        if b*s0*s0<=h*h*V or D*s1*s1>=HLO*HLO*v+(HLO*HLO*(D-B)*s0)//D:return False
        # upper bound on the positive derivative and the Lipschitz coefficient
        coeff=B-(HLO*HLO*v)//(s1*s1)
        if coeff<=0:return True
        # 2 [(b-EV/sigma0^2)/(E-1)] [(1-V)(b-V)/( (1-b)(L0-b)^2 )] (b/g) (2 U tau/P) < 1
        return 4*coeff*(D-v)*(B-v)*B*U*tau*D < (HLO*HLO-D*D)*(D-B)*d0**2*g*p
    easy=(b*b>=max(up((i+D//10)**2,i) for i in (l,r))*D)
    for it in range(42):
        den=max(B+d,up(B*D,D-d))
        if not den:return True
        A=g*D//den-d
        assert A>0
        if A+d>2*tau:return True
        U=up((6*D//5+r+up(d,2)-v)*D,A)
        if easy:
            A=g*D//B-d
            U=min(U,up((6*D//5+r-v)*D,A)) if L>=D//2 else U
        if U<L:return True
        # If a net pair has a nonzero current, both exchange pairs exist.
        if U==L and (b>V or v>B):return True
        C=max(min(c1,joint(U,b,V,False,B,v)),min(c2,joint(U,v,B,False,V,b)))
        J=max(min(a1,joint(U,b,V,True,0,0)),min(a2,joint(U,v,B,True,0,0)))
        W=v+A*L//D
        if W>2*C:return True
        rate=max(C,J)
        if 2*rate<p:return True
        slack=2*rate-p
        if C<J:
            if not C: # zero conversion feedback requires a zero lower bound W
                if W:return True
            else:slack-=W*(J-C)//C
        if slack<0:return True
        if local(U,J):return 2
        nxt=up(tau*slack,rate)
        if nxt>=d:break
        d=nxt
    return False
def certify():
    h=HHI
    zlo=6*D//1000
    stack=[(zlo,2*up((h-D)*D,h+D)-6*D//5,0,D,0,D)]
    count=projected=0
    while stack:
        box=stack.pop()
        count+=1
        outcome=reject(h,box)
        if outcome:
            projected+=int(outcome==2)
            continue
        widths=[(box[i+1]-box[i])*(4 if i==0 else 1) for i in (0,2,4)]
        assert max(widths)>300 and count<4000000,(count,box)
        i=2*widths.index(max(widths));mid=(box[i]+box[i+1])//2
        stack.append(box[:i+1]+(mid,)+box[i+2:])
        stack.append(box[:i]+(mid,)+box[i+1:])
    print('covered H <=',HHI,'units 1e-12; unrestricted transport; boxes',count,
          'leaves',(count+1)//2,'projected',projected,'directly excluded',(count+1)//2-projected)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    certify()
