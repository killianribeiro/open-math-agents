
import numpy as np, itertools, random, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def run(d, n=37, iters=40000):
    N=1<<d
    t=np.array([sum(((v>>i)&1)*3**i for i in range(d)) for v in range(N)])
    S=random.sample(range(N), n)
    def score(S):
        keys={}
        for a,b in itertools.combinations(S,2):
            k=t[a]+t[b]; keys[k]=keys.get(k,0)+1
        return sum(m*(m-1)//2 for m in keys.values())
    cur=score(S); best=cur; bestS=list(S)
    T=3.0
    for it in range(iters):
        i=random.randrange(n); new=random.randrange(N)
        if new in S: continue
        S2=list(S); S2[i]=new
        s2=score(S2)
        if s2>=cur or random.random()<np.exp((s2-cur)/T):
            S,cur=S2,s2
            if cur>best: best,bestS=cur,list(S)
        T=max(0.05,T*0.9998)
    return best,bestS
for d in (6,7):
    b,S=run(d, iters=15000 if d<7 else 12000)
    print(d,b,sorted(S)); sys.stdout.flush()

