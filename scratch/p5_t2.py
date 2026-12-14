
import sys; sys.path.insert(0,'/workspace/p5/scratch')
from p5_eval import *
rng=np.random.default_rng(1)
def path(rho,n_lines,rng,span=1.6):
    th=np.sort(rng.uniform(0,1,n_lines))*span*math.pi+rng.uniform(0,2*math.pi)
    V=[]
    for i in range(n_lines-1):
        a1,a2=th[i],th[i+1]
        A=np.array([[math.cos(a1),math.sin(a1)],[math.cos(a2),math.sin(a2)]])
        V.append(np.linalg.solve(A,[rho,rho]))
    return V
def inv(v): return v/(v@v)
res=[]
for trial in range(6):
    r,s=1.0,1.7
    Vr=path(1/(2*r),15,rng); Vs=path(1/(2*s),15,rng)
    P=np.array([np.zeros(2)]+[inv(v) for v in Vr+Vs]+list(rng.normal(0,1.5,(8,2))))
    e=evaluate(P); print('P1-disjoint',trial,{k:e[k] for k in ['EX','Def','N','D4','hull','maxclass','nfan','count_gap','energy_gap','fan_gap','hull_ok']}, gp(P))
# hyperbola families
for name,t in [('hyp-geom', 1.07**np.arange(-18,19)), ('hyp-arith', np.r_[np.arange(1,19)*0.37, -np.arange(1,20)*0.29]), ('hyp-rand', rng.uniform(0.2,5,37)*rng.choice([-1,1],37)),('hyp-pm-geom', np.r_[1.13**np.arange(0,19), -1.11**np.arange(0,18)])]:
    P=np.c_[t,1/t]; e=evaluate(P); print(name,{k:e[k] for k in ['EX','Def','N','D4','hull','maxclass','nfan','count_gap','energy_gap','fan_gap','hull_ok']}, gp(P))
