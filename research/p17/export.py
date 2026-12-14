
import numpy as np, json, sys
from lib import *
from build import gp_margin
import os
os.makedirs('results',exist_ok=True)
items=[('D334_gp_only_mcf13','from_best_mid_2.npy',None),
       ('D322_poor_valid_mid3409','/workspace/p16-erdos827/research/p10/best_mid.npy',2),
       ('D303_poor_valid_cs3450','/workspace/p16-erdos827/research/p10/cs3450.npy',0),
       ('tangent36cycle_L2355','tan_1.npy',None),
       ('nearregular_eps0.003_L1512','reg_0.003_1.npy',None),
       ('generic_greedy_D70','b_1.npy',None)]
summ=[]
for name,f,a in items:
    if a is None: Y=np.load(f); X=np.concatenate([[0],1/np.conj(Y)])
    else:
        X0=np.load(f); X=np.delete(X0,a)-X0[a]; X=np.concatenate([[0],X]); Y=1/np.conj(X[1:])
    L,EX,D,det=value(Y,1e-9,ret=True)
    json.dump({'name':name,'note':'X[0]=a=0; 37 points; re/im full precision','X':[[repr(float(z.real)),repr(float(z.imag))] for z in X],'L':int(L),'EX':int(EX),'D':int(D),'gp_margin':[float(g) for g in gp_margin(Y)]},open('results/%s.json'%name,'w'),indent=0)
    summ.append((name,L,EX,D))
    print(name,L,EX,D,gp_margin(Y),flush=True)
