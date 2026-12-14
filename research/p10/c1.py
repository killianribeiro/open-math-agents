
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
import random, cmath, time
random.seed(1)
Pt=complex(0.3,0.7); d1=cmath.exp(1j*0.4); d2=cmath.exp(1j*1.9)
U=[Pt]+[Pt+d1*random.uniform(0.5,6)*(random.choice([-1,1])) for _ in range(11)]+[Pt+d2*random.uniform(0.5,6)*random.choice([-1,1]) for _ in range(6)]
X=[]
for u in U:
    w=cmath.sqrt(u); X+=[w,-w]
X.append(cmath.sqrt(Pt+d2*2.345))
t0=time.time(); report("cs3450",np.array(X)); print("time",time.time()-t0)
