import numpy as np
from scipy.optimize import brentq
B=lambda L,M=2:2*np.log(np.sinh((M+1)*L/4)/np.sinh((M-1)*L/4))
for r in(2,10,100): print('ratio',r,'min drive',B(np.log(r)))
F=.4; print('coth(5)',1/np.tanh(5),'M=1.2',2*np.log(2.2/.2),'M=2 drive20 max L',brentq(lambda L:B(L)-20,1,40), 'M=2 mu12',brentq(lambda L:B(L)-12.3,1,40))
# proposed rate law for nonideal example
q1,p1,q2,p2=.450166,.549834,.549834,.450166
print('R(1,1)',q1+q2-p1-p2,'affinity',np.log(q2/p2/(q1/p1)))
x=1;y=1
dRdlx=-p1+2*(q2-p2)-p2; dRdly=q1+q2
print('JAA',dRdlx-1e-3,'JAB',dRdly,'JBA',-dRdlx,'JBB',-dRdly)
for K in(300,500):
    D=1e-7*np.eye(2); J=np.array([[dRdlx-1e-3,dRdly],[-dRdlx,-dRdly]]); k=np.array([[1.0001,.900332],[.900332,.810698]])
    print(K,np.linalg.eigvals((J-K*D)@(np.eye(2)+k*K)), np.linalg.eigvalsh(k))
# ATP: ratio needed for 2.2 kT
dG0=30.5/2.479 ; print('ATP/ADP ratio at 10 mM Pi for 2.2kT',np.exp(2.197-dG0)*1e-2)
