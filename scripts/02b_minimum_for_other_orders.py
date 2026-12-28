import json,time,numpy as np
from record import cell
s=cell(79); exec(s[:s.index('t0=time.time()')])
s=cell(81); exec(s[:s.index('t0=time.time()')])
t0=time.time()
extra={m:minF(2,[(0,1),(1,0),(1,2),(2,1)],{3:{1:m}},[[1,1,0,0],[0,0,1,1]],f"Brusselator type, order {m}",seeds=3) for m in (1.25,1.5,4,5)}
print(extra,time.time()-t0); json.dump(extra,open(__import__('os').environ['CS_WORKDIR']+'/.cache/minF_extra.json','w'))