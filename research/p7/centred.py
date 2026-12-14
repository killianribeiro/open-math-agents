from mcount import *
random.seed(1)
# u-plane: line L (12 pts incl P=0+... ) and L' (7 incl P)
Pt=complex(0.3,0.7)
d1=cmath.exp(1j*0.4); d2=cmath.exp(1j*1.9)
U=[Pt]+[Pt+d1*random.uniform(0.5,6)*(random.choice([-1,1])) for _ in range(11)]+[Pt+d2*random.uniform(0.5,6)*random.choice([-1,1]) for _ in range(6)]
X=[]
for u in U:
    w=cmath.sqrt(u); X+= [w,-w]
z=cmath.sqrt(Pt+d2*2.345); X.append(z*1.0)
print(len(X), "gp", gp(X), "M", Mcount(X))
