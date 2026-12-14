
import numpy as np, sys, json, itertools
# independent verification of a slack2 solution: circumradii of class triangles, GP of {0} U Y
f=sys.argv[1]; p=np.load(f+".npy"); s=json.load(open(f+".json")); n=len(s)
t=np.r_[0.0,p[:n-1]]; O=np.c_[np.cos(t),np.sin(t)]; Y=O+np.roll(O,-1,axis=0)
def R(a,b,c):
    A=np.linalg.norm(b-c);B=np.linalg.norm(a-c);C=np.linalg.norm(a-b)
    cr=abs((b-a)[0]*(c-a)[1]-(b-a)[1]*(c-a)[0])
    return A*B*C/(2*cr)
z=np.zeros(2)
c1=[R(z,Y[j],Y[(j+1)%n]) for j in range(n)]
c2=[R(z,Y[s[j]],Y[s[(j+1)%n]]) for j in range(n)]
print("class1 radii spread",max(c1)-min(c1),"mean",np.mean(c1))
print("class2 radii spread",max(c2)-min(c2),"mean",np.mean(c2))
P=np.vstack([z,Y]); m=len(P)
# scale-free GP: collinearity |sin| min, concyclicity: |Im cross ratio|/|cross ratio| min
Zc=P[:,0]+1j*P[:,1]
mins=min(abs(np.imag((Zc[j]-Zc[i])*np.conj(Zc[k]-Zc[i])))/abs(Zc[j]-Zc[i])/abs(Zc[k]-Zc[i]) for i,j,k in itertools.combinations(range(m),3))
minq=1e9
for a,b,c,d in itertools.combinations(range(m),4):
    cr=(Zc[a]-Zc[c])*(Zc[b]-Zc[d])/((Zc[a]-Zc[d])*(Zc[b]-Zc[c]))
    minq=min(minq,abs(cr.imag)/abs(cr))
print("min|sin| triples",mins,"min |Im cr|/|cr| quads",minq)
# full radius-class census at vertex 0: group all pairs by circumradius
rs=sorted((R(z,Y[i],Y[j]),i,j) for i,j in itertools.combinations(range(n),2))
cls=[];cur=[rs[0]]
for x in rs[1:]:
    if abs(x[0]-cur[-1][0])<1e-9*x[0]: cur.append(x)
    else: cls.append(cur); cur=[x]
cls.append(cur)
print("class sizes >=3:",sorted([len(c) for c in cls if len(c)>=3],reverse=True))
