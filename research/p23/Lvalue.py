
import numpy as np, sys, json, itertools
def R(a,b,c):
    A=np.linalg.norm(b-c);B=np.linalg.norm(a-c);C=np.linalg.norm(a-b)
    cr=abs((b-a)[0]*(c-a)[1]-(b-a)[1]*(c-a)[0]); return A*B*C/(2*cr)
for f in sys.argv[1:]:
    p=np.load(f+".npy"); s=json.load(open(f+".json")); n=len(s)
    t=np.r_[0.0,p[:n-1]]; O=np.c_[np.cos(t),np.sin(t)]; Y=O+np.roll(O,-1,axis=0)
    # the H3 vertex is a=0; report L(a)=EX+21D
    rs=sorted((R(np.zeros(2),Y[i],Y[j]),i,j) for i,j in itertools.combinations(range(n),2))
    cls=[];cur=[rs[0]]
    for x in rs[1:]:
        if abs(x[0]-cur[-1][0])<1e-9*x[0]: cur.append(x)
        else: cls.append(cur); cur=[x]
    cls.append(cur)
    EX=sum(max(len(c)-12,0)*len(c) for c in cls)
    D=0
    for c in cls:
        deg={}
        for _,i,j in c: deg[i]=deg.get(i,0)+1; deg[j]=deg.get(j,0)+1
        D+=sum(1 for v in deg.values() if v==2)
    print(f,"EX",EX,"D",D,"L",EX+21*D,"maxdeg",max(max(list({**{}}.values())+[0]) for c in cls))
