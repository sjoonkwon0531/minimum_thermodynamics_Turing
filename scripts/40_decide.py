"""Exact strict threshold question for positive rational x,M,R and rational H>1.
Is inf exp(Fc/2) < H? A solver timeout is reported as unknown. No floating logic.
Run with --emit FILE to export the unrestricted sparse case in SMT-LIB.
"""
import sys, argparse
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import z3 as z

def rat(x):
    return z.RealVal(str(Q(x)))
def test(x,M,R,H,ms=0,emit=None):
    assert x>0 and M>0 and R>=1 and H>1
    # The exact interior theorem gives a universal rejection below the
    # unrestricted minimum, and acceptance only if transport also suffices.
    if x==Q(1,10) and M==2:
        import csv
        with (Path(__file__).resolve().parents[1]/'data/octic.csv').open() as f:
            rows=list(csv.DictReader(f))
        def evaluate(c,t):return sum(int(a[c])*t**int(a['power']) for a in rows)
        if H**2<=24 or evaluate('Q',H**2)<=0:return 'no','octic'
        if R>=15 or evaluate('Z',1/R)<=0:return 'yes','octic and transport'
    tau=(H-1)/(H+1)
    if M*tau>2+2*x:return 'yes','exchange construction'
    # Exact necessary conditions. (B3) and (B6) are strict for a strict cap.
    if M*tau<=1+2*x+1/R:return 'no','transport'
    if x*x>=1+2*x:return 'no','large x'
    if x+x*x<=1 and M*tau<=(1+x)**2:return 'no','small x'
    if M==2:
        d=min(2*x,(1-tau)/2-(1-tau*tau)/(16*(1+2*x)))
        if M*tau<=1+2*x+x*x/(1-d):return 'no','B10a'
    # Try the independent B18a rational constructions within their proven range.
    if M==2 and x==Q(1,10):
        from importlib import import_module
        for y,E in import_module('47_parallel').upper():
            if y<=R and E<H**2:return 'yes','rational parallel witness'
    # Eliminate the contact scalar with both (B10) and (B11).
    # The weighted budget at any realizing graph is strictly below M*tau.
    zz=z.Real('ztest')
    S0=z.SolverFor('QF_NRA')
    if ms:S0.set(timeout=ms)
    gap=rat(M*tau-1-2*x)
    cost=gap-zz
    dd=rat(min(2*x,1/(M*(H*H-1))))
    loss=rat(x*x)-(1-dd)*zz
    S0.add(zz>0,zz<1,cost>0,rat(R)*zz>1-cost,
           cost*(rat(x)+zz)**2>rat(x*x)-zz,
           z.Or(cost*zz>loss,cost*(rat(x)+zz)**2>loss))
    if S0.check()==z.unsat:return 'no','one-variable certificate'
    # Sufficient real triangle with the conversion order equal to M.
    # L and A are gross turnovers multiplied by their positive denominators.
    r=z.Real('reverse')
    p=2*rat(x)+zz
    A=rat(M)*(1-r); C=1+p
    L=(rat(M)-(rat(M)+1)*r)*C*zz; G=A*(rat(x)+zz)**2
    tri=z.SolverFor('QF_NRA')
    tri.set(timeout=min(ms or 1600,1600))
    tri.add(zz>0, zz<1,rat(R)*zz>=1, r>0,r<1,A>C,L>G,
            (A-r*C)*(L-r*G)<rat(H*H)*r*(A-C)*(L-G))
    if tri.check()==z.sat:return 'yes','two-variable triangle'
    x,M,R,H=map(rat,(x,M,R,H))
    S=z.SolverFor('QF_NRA')
    if ms:S.set(timeout=ms)
    b,V,B,y,s=z.Reals('b V B y s')
    S.add(B>0,b>=0,V>=0,1>=b,1>=V,B>=b,B>=V,y>1,y<=R,s!=0)
    totals=[(b,V),(1-V,1-b),(B-V,B-b)] # cyclic orientation
    cells=[]; weights=[]
    J=[[-z.RealVal(1),b],[V,-B]]
    for i,((f,r),(sa,sb)) in enumerate(zip(totals,[(1,-1),(-1,0),(0,1)])):
        F,D,u,v=z.Reals('f%d d%d u%d v%d'%(i,i,i,i))
        a=z.Or(u!=0,v!=0)
        F0=f-F;D0=r-D
        # A slot is absent iff both one-way fluxes vanish.
        S.add(z.If(a,z.And(F>0,D>0,F!=D),z.And(F==0,D==0)))
        S.add(z.Or(z.And(F0>0,D0>0),z.And(F0==0,D0==0)))
        S.add(z.Implies(z.And(a,F0>0),F*D0!=F0*D))
        cells.append([(F,D,True),(F0,D0,False)])
        for j,w in enumerate((u,v)):
            weights.append(w)
            J[0][j]=J[0][j]+sa*(F-D)*w
            J[1][j]=J[1][j]+sb*(F-D)*w
    S.add(sum(z.If(w<0,-w,w) for w in weights)<=M)
    S.add(sum(z.If(w!=0,1,0) for w in weights)<=3)
    def cycle(P,Q0):
        S.add(z.Or(z.And(P==0,Q0==0),z.And(P<H*H*Q0,Q0<H*H*P)))
    for (f,r,_),(g,d,_) in cells: cycle(f*d,r*g)
    for edges in product(*cells):
        if not any(t[2] for t in edges):continue
        P=Q0=1
        for f,r,_ in edges:P=P*f;Q0=Q0*r
        cycle(P,Q0)
    (p,a),(l,j)=J
    S.add(p-a*s==x,l-j*s==-B*x*y*s,-j==B*y*(p-2*x),j<0,p>2*x)
    # p>2x requires an A-sensitive conversion or A exchange.
    S.add(z.Or(weights[0]!=0,weights[2]!=0))
    if emit:Path(emit).write_text('(set-logic QF_NRA)\n'+S.to_smt2())
    # A satisfiable full triangle with one active slot is a sufficient shortcut.
    # An unsatisfiable shortcut never rejects other supports.
    T=z.SolverFor('QF_NRA')
    T.add(*S.assertions())
    T.set(timeout=min(ms or 1000,1000))
    T.add(*[w==0 for w in weights[1:]],weights[0]==M,z.Real('f0')==b,z.Real('d0')==V)
    if T.check()==z.sat:return 'yes','single active conversion'
    ans=S.check()
    return ('yes','sparse SAT') if ans==z.sat else (('no','sparse UNSAT') if ans==z.unsat else ('unknown',S.reason_unknown()))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['x','M','R','H']:p.add_argument(k,type=Q)
    p.add_argument('--ms',type=int,default=0,help='per-call timeout, 0 for no final time limit')
    p.add_argument('--emit')
    a=p.parse_args()
    print(*test(a.x,a.M,a.R,a.H,a.ms,a.emit))
