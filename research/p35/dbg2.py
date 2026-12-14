
import numpy as np, itertools, sys
sys.argv=['x','7','0']
exec(open('/workspace/p35-erdos827/research/p35/cs_t.py').read().split('best=0')[0])
from collections import Counter
for trial in range(8):
    P,t=build()
    mids=Counter()
    for a,b in itertools.combinations(range(len(P)),2):
        m=(P[a]+P[b])/2; mids[(round(m.real,7),round(m.imag,7))]+=1
    top=[(k,v) for k,v in mids.most_common(4)]
    col,cyc,_=T10.gpvals(P)
    print(len(P), "t",np.round(t,3), top, "gp %.1e %.1e"%(col,cyc))
