
import sys, json, itertools, math, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,'/workspace/p35-erdos827/research/p10'); sys.path.insert(0,'/workspace/p35-erdos827/research/p6')
import t as T10
def load(f):
    if f.endswith('.npy'):
        P=np.load(f)
        if np.iscomplexobj(P): P=np.c_[P.real,P.imag]
        return [ (float(x),float(y)) for x,y in P ], False
    d=json.load(open(f))
    if isinstance(d,dict):
        for k in ('points','X','pts'):
            if k in d: d=d[k]; break
    pts=[(Fr(str(x)),Fr(str(y))) for x,y in d]
    return pts, True
def exact_decomp(pts):
    n=len(pts); z=pts
    def mul(u,v): return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])
    def sub(u,v): return (u[0]-v[0],u[1]-v[1])
    Qc={}; NZ={}
    for x,y in itertools.combinations(range(n),2):
        others=[i for i in range(n) if i not in (x,y)]
        W={i: mul(sub(z[i],z[x]),sub(z[i],z[y])) for i in others}
        cnt=0
        for b,c in itertools.combinations(others,2):
            u=W[b]; v=W[c]
            if u[1]*v[0]-u[0]*v[1]==0:
                Q=tuple(sorted((x,y,b,c))); Qc[Q]=Qc.get(Q,0)+1; cnt+=1
        NZ[(x,y)]=cnt
    return Qc,NZ
def float_decomp(pts,tol=1e-9):
    P=np.array(pts,float); z=P[:,0]+1j*P[:,1]; n=len(z)
    Qc={}; NZ={}
    for x,y in itertools.combinations(range(n),2):
        others=[i for i in range(n) if i not in (x,y)]
        w=(z[others]-z[x])*(z[others]-z[y]); w=w/np.abs(w)
        G=(w[:,None]*np.conj(w[None,:])).imag
        cnt=0
        for i,j in zip(*np.nonzero(np.triu(np.abs(G)<tol,1))):
            Q=tuple(sorted((x,y,others[i],others[j]))); Qc[Q]=Qc.get(Q,0)+1; cnt+=1
        NZ[(x,y)]=cnt
    return Qc,NZ
if __name__=='__main__':
  for f in sys.argv[1:]:
      pts,ex=load(f)
      Qc,NZ=(exact_decomp if ex else float_decomp)(pts)
      hist={}
      for k in Qc.values(): hist[k]=hist.get(k,0)+1
      M=sum(Qc.values()); one=hist.get(1,0); par=hist.get(2,0); orth=hist.get(6,0)
      P=np.array([(float(a),float(b)) for a,b in pts])
      try: brute=T10.bruteM(P)
      except Exception as e: brute='err'
      mc,con=T10.mcf(P)
      nz=sorted(NZ.values(),reverse=True)
      print("%s n=%d exact=%s RectPairs=%d hist=%s one=%d par=%d orth=%d sumE(brute)=%s mcf=%d topconics=%s maxNZ=%s avgNZ=%.2f #Z(NZ>0)=%d"%(f.split('/')[-1],len(pts),ex,M,dict(sorted(hist.items())),one,par,orth,brute,mc,con[:4],nz[:5],np.mean(nz),sum(1 for v in nz if v>0)),flush=True)
