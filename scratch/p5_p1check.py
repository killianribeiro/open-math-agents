
import sys, io, contextlib; sys.path.insert(0,'/workspace/p5/scratch')
from p5_eval import *
for fn in ['scratch_p1_shared.py','scratch_p1_disjoint.py']:
    ns={}
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(open('/workspace/p1-erdos827/research/'+fn).read(), ns)
    P=np.asarray(ns['P'],float)
    print(fn, P.shape)
    if len(P)==37:
        e=evaluate(P); print({k:e[k] for k in ['EX','Def','N','D4','hull','maxclass','fans','count_gap','energy_gap','fan_gap','hull_ok','count_ok','energy_ok','fan_ok']})
