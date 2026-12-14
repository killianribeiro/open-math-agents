# exact (Fraction) check of the leaf's conic cap for a rational point set:
# for every 4-subset with a unique rectangular conic through it (rank 4), count the points of X on
# that conic and the number of central-symmetry classes among them; report the max classes.
# (Orthocentric 4-sets have a pencil; any conic of that pencil through a 5th point is the unique
# conic of a non-orthocentric 4-subset, so it is covered.)
import sys, json, itertools
from fractions import Fraction as Fr
P=[(Fr(a),Fr(b)) for a,b in json.load(open(sys.argv[1]))]
n=len(P)
row=lambda p:[p[0]*p[0]-p[1]*p[1], 2*p[0]*p[1], p[0], p[1], Fr(1)]
R=[row(p) for p in P]
def null4(rows):
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(5):
        k=next((i for i in range(r,4) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]
        inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(4):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==4: break
    if r<4: return None
    free=[c for c in range(5) if c not in piv][0]
    v=[Fr(0)]*5; v[free]=Fr(1)
    for i,c in enumerate(piv): v[c]=-M[i][free]
    return v
seen=set(); best=(0,0,None)
for q in itertools.combinations(range(n),4):
    v=null4([R[i] for i in q])
    if v is None: continue
    if v[0]==0 and v[1]==0: continue
    on=tuple(i for i in range(n) if sum(a*b for a,b in zip(v,R[i]))==0)
    if len(on)<=12 or on in seen: continue
    seen.add(on)
    A,B,D,E,F=v; den=A*A+B*B
    cx=-(A*D+B*E)/(2*den); cy=(A*E-B*D)/(2*den)
    S=set(P[i] for i in on); cls=0; used=set()
    for i in on:
        p=P[i]
        if p in used: continue
        cls+=1; used.add(p); used.add((2*cx-p[0],2*cy-p[1]))
    if cls>best[0]: best=(cls,len(on),on)
print('conics with >12 points:',len(seen),'max symmetric classes:',best[:2])
