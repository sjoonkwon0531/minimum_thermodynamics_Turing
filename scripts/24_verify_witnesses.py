"""Independent 80-digit reconstruction from log parameters, no optimizer or script 22 imports.
Cycles are enumerated by all vertex permutations and parallel-edge products.
The generalized roots are neutral K values, distinct from the K=1 instability test."""
import json,csv,sys
from pathlib import Path
from itertools import permutations,product
import mpmath as m
m.mp.dps=80
D=Path(__file__).resolve().parent.parent/'data'
def cycle_bounds(edges,p,q,n):
    adj={}
    for i,(s,t) in enumerate(edges):
        z=m.log(p[i]/q[i])
        adj.setdefault((s,t),[]).append((i,z))
        adj.setdefault((t,s),[]).append((i,-z))
    f=[m.mpf(0)]*len(edges)
    for k in range(2,n+2):
        for vs in permutations(range(n+1),k):
            if vs[0]!=min(vs) or (k>2 and vs[1]>vs[-1]):continue
            for path in product(*(adj.get((u,v),[]) for u,v in zip(vs,vs[1:]+vs[:1]))):
                if len(set(i for i,z in path))<k:continue
                z=abs(sum(y for i,y in path))
                for i,y in path:f[i]=max(f[i],z)
    return f
def verify(o):
    n=o['species']; E=o['reactions']; ne=len(E); name=o['name']
    h=[m.exp(m.mpf(x)) for x in o['parameters']]
    orders=m.matrix(ne,n)
    if n==2:
        a,b=h[:2]
        if name.startswith('Brusselator'):flows=[a,a,b,b]; cat=3
        elif name=='Schnakenberg':flows=[a,a+b,b,b];cat=3
        else:
            assert name=='Gray-Scott'
            flows=[a+b,a,a,b];cat=2
        orders[cat,0]=m.mpf(o['order'])
        q=h[2:2+ne];p=[v+j for v,j in zip(q,flows)]
        c,d=h[-4:-2],h[-2:]
    else:
        p,q,d,c=h[:ne],h[ne:2*ne],h[-2*n:-n],h[-n:]
        for e,t in enumerate(name.split()[1:],ne-2):
            i,j=t[0],t[2];assert E[e]==[ord(i)-64,ord(j)-64]
            orders[e,ord(t[4])-65]=2 if '2' in t else 1
    assert sum(orders)==o['order']
    S=m.matrix(n,ne); R=m.matrix(ne,n+1)
    for e,(u,v) in enumerate(E):
        if u:S[u-1,e]=-1
        if v:S[v-1,e]=1
        R[e,u]=p[e];R[e,v]=-q[e]
    L=S*R
    x=m.matrix([1]+list(m.lu_solve(L[:,1:],-L[:,0])))
    assert min(x)>0 and m.norm(L*x,m.inf)<m.mpf('1e-50')
    J=S*(R[:,1:]*m.diag(list(x)[1:])+m.diag(list(R*x))*orders)
    eig=lambda a:list(m.eig(a,left=False,right=False))
    s0,s1=[max(map(m.re,eig(m.diag([1/t for t in c])*(J-k*m.diag(d))))) for k in [0,1]]
    assert s0<0<s1
    for obs,stored in zip([s0,s1],[o['largest_real_part_K0'],o['largest_real_part_K1']]):
        assert abs(obs/stored-1)<1e-12
    K=[m.re(z) for z in eig(m.diag([1/t for t in d])*J) if m.re(z)>0 and abs(m.im(z))<m.mpf('1e-40')]
    assert K
    f=cycle_bounds(E,p,q,n)
    F=max(f[i] for i in range(ne) if sum(orders[i,:]))
    assert abs(F-o['Fc'])<1e-13 and F>2*m.log((sum(orders)+1)/(sum(orders)-1))
    lam=[m.mpf(0)]*n
    for e,(u,v) in enumerate(E):
        if u:lam[u-1]+=q[e]*x[v]
        if v:lam[v-1]+=p[e]*x[u]
    T=[sum(abs(orders[e,i])*m.tanh(f[e]/4) for e in range(ne)) for i in range(n)]
    k=max(K);chi=k*min(d[i]/lam[i] for i in range(n) if sum(orders[:,i]))
    slack=sum(T)-1-chi
    refined=sum(T[i]*lam[i]/(lam[i]+k*d[i]) for i in range(n))-1
    assert 0<refined<=slack+m.mpf('1e-45')
    return [name,len(K)]+[m.nstr(z,22) for z in (F,s0,s1,min(K),max(K),chi,slack,refined)]
if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
    out.mkdir(parents=True,exist_ok=True)
    rows=[verify(o) for o in json.loads((D/'minimum_loop_affinity.json').read_text())]
    with (out/'witness_checks.csv').open('w',newline='') as file:
        w=csv.writer(file);w.writerow(['model','roots','Fc','alpha0','alpha1','K_low','K_high','chi_high','slack_Eq7','slack_weighted']);w.writerows(rows)
    print('passed',len(rows),'neutral roots',sum(r[1] for r in rows),'min Eq. (7) slack',min(float(r[-2]) for r in rows))
