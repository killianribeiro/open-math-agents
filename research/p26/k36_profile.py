"""Explicit combinatorial 'counterexample' to closing H3 by class counting alone (route (b)).
Decompose E(K_36) into: 6 Hamiltonian cycles, one 35-edge Hamiltonian path, one single edge,
21 perfect matchings.  Every class graph has max degree 2, the classes partition all 630 pairs,
every vertex has total degree 35, and L = EX + 21*D = 13507 > 13481 with D = 250 (sum of d_c).
So any proof of H3 in the regime D >= 250 must use geometry, not just the degree/partition constraints."""
from itertools import combinations
INF=35
def walecki(j):
    seq=[j]
    for t in range(1,18):
        seq.append((j+t)%35); 
        if len(seq)<35: seq.append((j-t)%35)
    return [INF]+seq   # cycle INF, j, j+1, j-1, ..., back to INF
cycles=[walecki(j) for j in range(17)]
E=lambda c:[frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))]
used=set()
for c in cycles:
    es=E(c); assert len(set(es))==36
    assert not (used & set(es)); used|=set(es)
allE={frozenset(p) for p in combinations(range(36),2)}
M=allE-used; assert len(M)==18 and len(set().union(*M))==36  # leftover perfect matching
classes=[]
for c in cycles[:6]: classes.append(E(c))
es=E(cycles[6]); classes.append(es[:-1]); classes.append(es[-1:])   # 35-edge path + single edge
for c in cycles[7:]:
    es=E(c); classes.append(es[0::2]); classes.append(es[1::2])       # 10 cycles -> 20 matchings
classes.append(sorted(M,key=sorted))
assert sum(len(c) for c in classes)==630 and set().union(*map(set,classes))==allE
EX=D=0; prof=[]
for c in classes:
    deg={}
    for e in c:
        for v in e: deg[v]=deg.get(v,0)+1
    assert max(deg.values())<=2
    k=len(c); d=sum(1 for v in deg.values() if v==2)
    EX+=k*max(k-12,0); D+=d; prof.append((k,d))
from collections import Counter
print('profile',sorted(Counter(prof).items(),reverse=True))
print('EX',EX,'D',D,'L',EX+21*D,'threshold 13481 ->','FAILS' if EX+21*D>13481 else 'ok')
