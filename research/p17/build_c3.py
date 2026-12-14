
import numpy as np, sys, time, random
from build import polish, gp_margin, class_stats, Lval
from lib import *
n=36
def make(seed):
    rng=np.random.default_rng(seed)
    z=rng.uniform(0.7,1.4,12)*np.exp(2j*np.pi*rng.uniform(0,1,12))
    w=np.exp(2j*np.pi/3)
    return np.concatenate([z,w*z,w*w*z])
def rotperm(I,J):
    idx={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
    rp=np.zeros(len(I),dtype=int)
    for e,(i,j) in enumerate(zip(I,J)):
        a,b=(int(i)+12)%36,(int(j)+12)%36
        rp[e]=idx[(min(a,b),max(a,b))]
    return rp
def find(par,x):
    while par[x]!=x:
        par[x]=par[par[x]]; x=par[x]
    return x
def comps(par):
    d={}
    for e in range(len(par)): d.setdefault(find(par,e),[]).append(e)
    return list(d.values())
def build_c3(seed,tmax,gpthr=1e-7,verbose=False,maxtry=40):
    rnd=random.Random(seed); Y=make(seed)
    I,J,_=rho_pairs(Y); rp=rotperm(I,J); rp2=rp[rp]
    par=list(range(len(I)))
    t0=time.time(); fails=set()
    while time.time()-t0<tmax:
        rho=rho_pairs(Y)[2]
        C=comps(par); C.sort(key=lambda c:rho[c[0]])
        classesE=[c for c in C if len(c)>=2]
        cands=[]
        for gi in range(len(C)):
            for gj in range(gi+1,min(gi+4,len(C))):
                A=C[gi];B=C[gj]
                key=(min(A),min(B),len(A),len(B))
                if key in fails: continue
                p2=list(par)
                for m in (lambda e:e, lambda e:rp[e], lambda e:rp2[e]):
                    ra,rb=find(p2,m(A[0])),find(p2,m(B[0]))
                    if ra!=rb: p2[ra]=rb
                C2=comps(p2); bad=False
                touched=[c for c in C2 if (set(c)&set(A)) or (set(c)&set(B)) or (set(c)&set(rp[A])) or (set(c)&set(rp[B]))]
                for c in touched:
                    if class_stats(c,I,J)[2]>2: bad=True;break
                if bad: continue
                new=Lval(C2,I,J)[0]-Lval(C,I,J)[0]
                gap=abs(rho[A[0]]-rho[B[0]])/rho[A[0]]
                cands.append((new/(gap+0.01)+rnd.random()*0.1,new,gap,p2,key))
        if not cands: break
        cands.sort(key=lambda t:-t[0]); ok=False
        for sc,new,gap,p2,key in cands[:maxtry]:
            E=[c for c in comps(p2) if len(c)>=2]
            Z,r=polish(Y,E,I,J)
            if r<1e-12 and min(gp_margin(Z))>gpthr:
                Y=Z;par=p2;ok=True;break
            fails.add(key)
        if not ok: break
        if verbose: print(Lval([c for c in comps(par) if len(c)>=2],I,J),flush=True)
    return Y
if __name__=="__main__":
    seed=int(sys.argv[1]); Y=build_c3(seed,float(sys.argv[2]),verbose=True)
    L=value(Y,1e-9,ret=True)
    print('C3 seed',seed,'L',L[0],'EX',L[1],'D',L[2],'gp',gp_margin(Y),flush=True)
    np.save('c3_%d.npy'%seed,Y)
