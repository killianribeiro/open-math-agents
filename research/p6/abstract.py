import itertools, collections, sys
n=37
P=range(n)
def col(T):
    s=sum(T)%n
    return min(s,(-s)%n)
tris=list(itertools.combinations(P,3))
C={T:col(T) for T in tris}
# edge stats
E=0; maxdeg=0; Def=0
for b,c in itertools.combinations(P,2):
    cnt=collections.Counter(C[tuple(sorted((a,b,c)))] for a in P if a not in(b,c))
    maxdeg=max(maxdeg,max(cnt.values()))
    e=sum(v*(v-1) for v in cnt.values())
    Def+=34-e
EX=0;N=0
for a in P:
    cnt=collections.Counter(C[T] for T in tris if a in T)
    for m in cnt.values():
        EX+=m*max(m-12,0); N+=m*(m-1)
def distinct(S):
    cs=[C[T] for T in itertools.combinations(S,3)]
    return len(set(cs))==len(cs)
D4=sum(1 for Q in itertools.combinations(P,4) if not distinct(Q))
good5=sum(1 for Q in itertools.combinations(P,5) if distinct(Q))
print("maxdeg",maxdeg,"Def",Def,"EX",EX,"N",N,"D4",D4,"good5",good5)
print("count",23310+21*Def<=EX,"energy",778554<=46*D4+N,"fan",N+18*Def<=803862,"hull needs",(222+Def)//38)
