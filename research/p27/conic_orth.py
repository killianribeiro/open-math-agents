
import itertools, random, sys
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); NK=int(sys.argv[3]); iters=int(sys.argv[4])
# point = (sign, k); sign in {+1,-1}
def score(pts):
    o=0;c=0
    for Q in itertools.combinations(pts,4):
        if sum(k for s,k in Q)==0:
            neg=sum(1 for s,k in Q if s<0)
            if neg%2: o+=1
            else: c+=1
    return o,c
def build(K,S):
    pts=[]
    for k,s in zip(K,S):
        if s in (1,2): pts.append((1,k))
        if s in (-1,2): pts.append((-1,k))
    return pts
def val(K,S):
    o,c=score(build(K,S)); return o-50*c,o,c
K=random.sample(range(-L,L+1),NK); S=[random.choice([1,-1,2]) for _ in K]
cur=val(K,S); best=(0,None)
T=2.0
for it in range(iters):
    K2=list(K);S2=list(S)
    i=random.randrange(NK)
    if random.random()<0.5:
        nk=random.randint(-L,L)
        if nk in K2: continue
        K2[i]=nk
    else: S2[i]=random.choice([1,-1,2])
    v=val(K2,S2)
    if v[0]>=cur[0] or random.random()<2.718**((v[0]-cur[0])/T):
        K,S,cur=K2,S2,v
        if cur[2]==0 and cur[1]>best[0]: best=(cur[1],sorted(zip(K,S)),len(build(K,S)))
    T=max(0.05,T*0.999)
print("L",L,"NK",NK,"best orth on one conic",best)

