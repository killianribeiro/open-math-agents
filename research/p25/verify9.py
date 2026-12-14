import json,glob,numpy as np,itertools,sys
from odd import points
f=[g for g in glob.glob('odd_9_*.json') if json.load(open(g))['good']][0]
d=json.load(open(f)); n=d['n']; s=d['orders'][0]
def circ(p,q):
    # circumradius of triangle 0,p,q
    a=np.linalg.norm(p); b=np.linalg.norm(q); c=np.linalg.norm(p-q); cr=abs(p[0]*q[1]-p[1]*q[0])
    return a*b*c/(2*cr)
goods=sorted(d['good'],key=lambda g:-min(g['mins'],g['minq']))
for g in goods[:3]:
    X=points(np.array(g['th']))
    c1=[circ(X[i],X[(i+1)%n]) for i in range(n)]
    c2=[circ(X[s[j]],X[s[(j+1)%n]]) for j in range(n)]
    allr=sorted(circ(X[i],X[j]) for i,j in itertools.combinations(range(n),2))
    print('mins %.2e minq %.2e'%(g['mins'],g['minq']),'class1',np.ptp(c1),np.mean(c1),'class2',np.ptp(c2),np.mean(c2))
    print('  th',np.round(np.r_[0,g['th']]%(2*np.pi),4).tolist())
    print('  X',np.round(X,4).tolist())
print(len(d['good']))
