
import itertools, re
from collections import Counter
txt=open('best883.txt').read().split('\n',1)[1]
P=[tuple(map(int,t.split(','))) for t in re.findall(r'\(([-\d,]+)\)',txt)]
def par(S):
    c=Counter(tuple(a[i]+b[i] for i in range(len(a))) for a,b in itertools.combinations(S,2))
    return sum(m*(m-1)//2 for m in c.values())
print([Counter(p[i] for p in P) for i in range(5)])
# find a large subset that is an affine cube: try greedy - points whose coordinates take 2 values per axis
from itertools import product
best=None
for choice in product(*[[(0,1),(1,2),(0,2)]]*5):
    S=[p for p in P if all(p[i] in choice[i] for i in range(5))]
    if best is None or len(S)>len(best[0]): best=(S,choice)
print(len(best[0]), best[1], par(best[0]))
rest=[p for p in P if p not in best[0]]; print(rest)
