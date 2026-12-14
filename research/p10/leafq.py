
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10'); sys.path.insert(0,'/workspace/p5/scratch')
from t import *
from p5_eval import evaluate
import mid
for name,X in [("cs3450",np.load("cs3450.npy")),("mid3409",mid.build(0,False)),("cube1674",np.load("best_cube.npy"))]:
    e=evaluate(toR(X)); print(name,"M",fastM(X),{k:(int(v) if isinstance(v,(int,np.integer)) else v) for k,v in e.items()}); sys.stdout.flush()
