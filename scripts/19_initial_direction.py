"""Initial direction of every pattern branch without the cubic coefficient, the grid, or the continuation code (Sec. S8).
x and y are sums of cosines up to 4 pi j s. The first coefficient of x is fixed at eps times the uniform value, and the drive and the other coefficients
are found by Newton iteration with 60 digits. The drive at eps=1e-4 is compared with that at eps=1e-12, which is the onset. About 10 minutes on two cores."""
import os, sys, json, csv, collections, multiprocessing as mp
from mpmath import mp as M, mpf, matrix, lu_solve, cos, exp, pi
here=os.path.dirname(os.path.abspath(__file__)); data=os.path.join(here,'..','data'); M.dps=60; NQ,m=16,4
CS=[[cos(pi*k*(2*i+1)/(2*NQ)) for i in range(NQ)] for k in range(m+1)]
def coef(p,T):
    if p[0]=='one': e,X,r=mpf(p[3]),mpf(p[4]),exp(T); return (e,e*X,mpf(0),mpf(0),mpf(1),mpf(1),r,mpf(1)),(0,0,0,0,0,0,r,0)
    w,c=[mpf(v) for v in p[3]],mpf(p[4]); a,b,f,g=exp(c*T/2),exp(-c*T/2),exp(T/2),exp(-T/2)
    return (w[0],w[0],w[1]*b,w[1]*a,w[2],w[2],w[3]*f,w[3]*g),(0,0,-c/2*w[1]*b,c/2*w[1]*a,0,0,w[3]*f/2,-w[3]*g/2)
def solve(p,j,eps,T,x0,y0):
    """unknowns: x_0, y_0, x_2..x_m, T; equations: projections 0..m of the equation for x, and the mean of the sum of both equations"""
    DA,DB=mpf(p[1])*(pi*j)**2,mpf(p[2])*(pi*j)**2; x=[x0,eps*x0]+[mpf(0)]*(m-1); amp=eps*x0
    for it in range(40):
        (kA,kX,kB,kY,q1,p1,q2,p2),d=coef(p,T); h=[None]+[-(DA*k*k+kA)/(DB*k*k+kB) for k in range(1,m+1)]
        dh=[None]+[(DA*k*k+kA)/(DB*k*k+kB)**2*d[2] for k in range(1,m+1)]; J=matrix(m+2,m+2); F=matrix(m+2,1)
        for i in range(NQ):
            X=sum(x[k]*CS[k][i] for k in range(m+1)); Y=y0+sum(h[k]*x[k]*CS[k][i] for k in range(1,m+1)); S=q1*Y-p1*X+X*X*(q2*Y-p2*X)
            Sx=-p1+2*X*q2*Y-3*p2*X*X; Sy=q1+q2*X*X; ST=X*X*(d[6]*Y-d[7]*X)+Sy*sum(dh[k]*x[k]*CS[k][i] for k in range(1,m+1))
            for k in range(m+1):
                c=CS[k][i]*(1 if k==0 else 2)/NQ; F[k]+=c*S; J[k,0]+=c*Sx; J[k,1]+=c*Sy; J[k,m+1]+=c*ST
                for l in range(2,m+1): J[k,l]+=c*CS[l][i]*(Sx+Sy*h[l])
        F[0]+=kX-kA*x[0]; J[0,0]-=kA
        for k in range(1,m+1):
            F[k]-=(DA*k*k+kA)*x[k]
            if k>1: J[k,k]-=DA*k*k+kA
        F[m+1]=kX-kA*x[0]+kY-kB*y0; J[m+1,0]=-kA; J[m+1,1]=-kB; J[m+1,m+1]=d[3]-d[2]*y0
        for k in range(1,m+1):          # rows have the size of the amplitude
            s=1/amp; F[k]*=s
            for l in range(m+2): J[k,l]*=s
        u=lu_solve(J,-F); x[0]+=u[0]; y0+=u[1]; T+=u[m+1]
        for l in range(2,m+1): x[l]+=u[l]
        if abs(u[m+1])<mpf(10)**-32 and abs(u[0])<mpf(10)**-32*abs(x[0]): return T,x,y0
    return None
def run(a):
    import turing_branches as tb
    g,i,p,j,T=a; u=tb.uniform(p,T,tb.np.zeros(2) if g==0 else tb.uniform_from_zero(p,T)); x0,y0=[mpf(float(v)) for v in tb.np.exp(u)]
    try: o=solve(p,j,mpf(10)**-12,mpf(T),x0,y0); q=solve(p,j,mpf(10)**-4,o[0],o[1][0],o[2])
    except Exception as e: return g,i,None,repr(e)[:60]
    if o is None or q is None or abs(o[0]-T)>1e-6: return g,i,None,'no convergence'
    return g,i,float(q[0]-o[0]),float(o[0]-T)
if __name__=='__main__':
    sys.path.insert(0,here); import turing_branches as tb
    par=json.load(open(os.path.join(data,'branch_parameters.json'))); C=[r for r in csv.DictReader(open(os.path.join(data,'branches_first_mode.csv'))) if r['lowest_point'] in ('fold','onset')]
    J=[]
    for r in C:
        g,i=int(r['exchanged_both']),int(r['record']); p=(('one',*par['one'][i]) if g==0 else ('two',*par['two'][i])); J.append((g,i,p,int(r['first_mode']),float(r['Fc_first_onset'])/tb.Fc(p,1.)))
    with mp.get_context('spawn').Pool() as P: R=P.map(run,J,chunksize=8)
    ok=[q for q in R if q[2] is not None]; print('branches:',len(R),' solved:',len(ok),' failed:',[q for q in R if q[2] is None][:20])
    print('change of the drive and type of the lowest point:',dict(collections.Counter(('lower' if q[2]<0 else 'higher',r['lowest_point']) for q,r in zip(R,C) if q[2] is not None)))
    print('smallest absolute change of the drive: %.2e  largest difference of the onset to script 15: %.2e'%(min(abs(q[2]) for q in ok),max(abs(q[3]) for q in ok)))
