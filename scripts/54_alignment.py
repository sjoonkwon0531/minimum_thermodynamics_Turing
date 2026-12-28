"""Check the coefficients in the supplied Lean sources against the rational expressions in S3. Run on trusted proof sources only."""
if not __debug__:raise RuntimeError("assertions required")
import sympy as s, csv,re
from pathlib import Path as P
z,u,E=s.symbols('z u E')
def read(name,text):
    line=re.search(r'^def '+name+r' .*?\n  (.*)$',text,re.M)[1]
    assert re.fullmatch('[0-9zEu()+ *^/-]+',line)
    return s.sympify(line.replace('^','**'),locals={'E':E,'z':z,'u':u})
root=P(__file__).resolve().parents[1]
d=root/'lean_bulk'
a=(d/'Algebraic.lean').read_text()
fi=list(csv.DictReader((root/'data/octic.csv').open()))
for tag,k,t,f in [('cost','Q',E,'Isolate'),('critical','Z',z,'Algebraic')]:
    poly=s.expand(read(tag,(d/(f+'.lean')).read_text()))
    assert poly==sum(int(r[k])*t**int(r['power']) for r in fi)
n,b=read('num',a),read('den',a)
p=1+s.Rational(1,5)+z;g=(s.Rational(1,10)+z)**2/z
A=g*(g+1-p)/p
assert s.expand(n+250*z**2*(5*z+6)*(2*u-1)*(1+p*u)*(1+u)**2)==0
assert s.cancel(b+250*z**2*(5*z+6)*(((2-p)*u-1)*(1+u)**2-8*A*u**2))==0
for v,m,f in [(z,'stationZ',50*u*u*z*(1+u)**2*(2*u-1)),(u,'stationU',50*u*z*z*(1+u)*(5*z+6))]:
    assert s.expand(s.diff(n,v)*b-n*s.diff(b,v)-f*read(m,a))==0
print('Lean and symbolic polynomials match exactly.')
