"""Symbolic and rational checks of the fixed-chi construction, Eqs. (A1) and (A2).
Write the eight plotted examples with exact rational coefficients."""
from pathlib import Path
import csv,sys
import sympy as s
from fractions import Fraction as Q
def examples():
    for j in range(1,9):
        x=Q(j,10); M=2
        limit=(M+1+x)/(M-1-x)
        r=Q(9,8)*limit
        a,b=(M-1)*r-(M+1),r+1
        g=(a-x*b)/(2*(1+x)); A=x*(b+g); h=A+g; D=b*h/(a-h)
        # unit concentrations give negative trace for these M=2 examples
        assert min(g,A,D)>0 and a-g-b<0 and A/(b+g)==x
        assert (g+A-a)*(b+D)+a*b==0 and h-a<0 and A*D>g*b
        assert (1+x)<M*(r-1)/(r+1)
        yield [M,x,limit,r,g,A,D,g*b/(A*D)]
def symbolic():
    M,x,r,K=s.symbols('M chi r K')
    a=(M-1)*r-(M+1); b=r+1
    g=(a-x*b)/(2*(1+x)); A=x*(b+g); h=A+g; D=b*h/(a-h)
    d=s.Symbol('d')
    P=(g+K*A-a)*(b+K*d)+a*b
    for expr in [a-x*b-(M-1-x)*(r-(M+1+x)/(M-1-x)),2*h-a-x*b,
                 A/(b+g)-x,P.subs(d,D)-(K-1)*(A*D*K-g*b),
                 s.diff(P,d).subs(K,1)-(h-a),
                 M*(r-1)/(r+1)-1-x-(a-x*b)/b]:
        assert s.cancel(expr)==0
    print('six exact rational-function identities passed')
if __name__=='__main__':
    symbolic()
    dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
    dest.mkdir(parents=True,exist_ok=True)
    with (dest/'fixed_chi.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['M','chi','r_limit','r','gamma','dA','dB','other_root_K'])
        for row in examples():w.writerow(row)
    print('eight rational examples passed')
