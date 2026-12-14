
import numpy as np, itertools, random, sys
random.seed(int(sys.argv[1])); d=int(sys.argv[2]); q=int(sys.argv[3]); n=37
P=np.array(list(itertools.product(range(q),repeat=d))); N=len(P)
# collinear triples
col=[set() for _ in range(N)]
trip=[]
for a,b,c in itertools.combinations(range(N),3):
    u=P[b]-P[a]; v=P[c]-P[a]
    M=np.outer(u,v)-np.outer(v,u)
    if not M.any(): trip.append((a,b,c))
tid={}
for k,(a,b,c) in enumerate(trip):
    for x in (a,b,c): col[x].add(k)
print("N",N,"collinear triples",len(trip)); sys.stdout.flush()
key=[[None]*N for _ in range(N)]
base=2*q-1
w=np.array([base**i for i in range(d)])
K=(P@w)
def score(S):
    Ss=set(S)
    keys={}
    for a,b in itertools.combinations(S,2):
        k=K[a]+K[b]; keys[k]=keys.get(k,0)+1
    par=sum(m*(m-1)//2 for m in keys.values())
    bad=0
    for k in set().union(*[col[x] for x in S]):
        a,b,c=trip[k]
        if a in Ss and b in Ss and c in Ss: bad+=1
    return par-60*bad, par, bad
S=random.sample(range(N),n); cur=score(S); best=(-1,)
T=5.0
for it in range(int(sys.argv[4])):
    i=random.randrange(n); new=random.randrange(N)
    if new in S: continue
    S2=list(S); S2[i]=new; s2=score(S2)
    if s2[0]>=cur[0] or random.random()<np.exp((s2[0]-cur[0])/T):
        S,cur=S2,s2
        if cur[2]==0 and cur[1]>(best[0] if best[0]>=0 else -1): best=(cur[1],sorted(S))
    T=max(0.1,T*0.9997)
print(d,q,"best valid parallelograms",best[0]); print(best[1] if len(best)>1 else None)

