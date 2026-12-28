"""Sharp infimum at fixed scaled wavenumber, with freely varying drive and order."""
from math import sqrt
from scipy.optimize import brentq
def opt(x):
    if x+x*x<=1: return x*x
    if x*x>=1+2*x: return 0.
    return brentq(lambda z:(x+z)**3+z-x-2*x*x,0,x*x,xtol=2e-15)
def bound(x):
    if x==0: return 1.
    z=opt(x)
    return 1+2*x+z+(x*x-z)/(x+z)**2
def ceiling(R):
    return min(sqrt(2)-1,(1-1/R)/2)
def capped(x,R):
    """Return z, limiting q and optimal weighted cost at cap R >= 1."""
    assert x>0 and R>=1
    cross=(1+sqrt(1+4*R*(1+x)))/(2*R)-x
    z=max(opt(x),min(1/R,cross))
    q=min(1.,R*z,z*(1+2*x+z)/(x+z)**2)
    return z,q,2+2*x+z-q
