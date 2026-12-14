
def orthoc(a,b,c):
    a1,a2=b[0]-c[0],b[1]-c[1]; r1=a[0]*a1+a[1]*a2
    b1,b2=a[0]-c[0],a[1]-c[1]; r2=b[0]*b1+b[1]*b2
    det=a1*b2-a2*b1
    if det==0: return None
    return ((r1*b2-a2*r2)/det, (a1*r2-r1*b1)/det)
def col(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])==0
def det4(M):
    def det(m):
        if len(m)==1: return m[0][0]
        return sum(((-1)**j)*m[0][j]*det([row[:j]+row[j+1:] for row in m[1:]]) for j in range(len(m)) if m[0][j]!=0)
    return det(M)
def cyc(p,q,r,s): return det4([[x[0]**2+x[1]**2,x[0],x[1],1] for x in (p,q,r,s)])==0
def ok_add(S,p):
    if p in S: return False
    for q,r in itertools.combinations(S,2):
        if col(p,q,r): return False
    for q,r,s in itertools.combinations(S,3):
        if cyc(p,q,r,s): return False
    return True

