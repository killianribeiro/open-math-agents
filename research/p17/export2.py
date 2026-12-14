
import numpy as np, json
from lib import *
from build import gp_margin
Y=np.load('c3_1.npy'); X=np.concatenate([[0],1/np.conj(Y)])
L,EX,D,det=value(Y,1e-9,ret=True)
json.dump({'name':'C3symmetric_D102','note':'X[0]=a=0; C3 rotation symmetric about a','X':[[repr(float(z.real)),repr(float(z.imag))] for z in X],'L':int(L),'EX':int(EX),'D':int(D),'gp_margin':[float(g) for g in gp_margin(Y)]},open('results/C3symmetric_D102.json','w'),indent=0)
