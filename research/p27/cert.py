
import sympy as sp, itertools
x0,x1,y0,y1,b0,b1,c0,c1,A,B,D,E,Fc=sp.symbols('x0 x1 y0 y1 b0 b1 c0 c1 A B D E F')
def f(p): return A*(p[0]**2-p[1]**2)+2*B*p[0]*p[1]+D*p[0]+E*p[1]+Fc
X=(x0,x1);Y=(y0,y1);Bp=(b0,b1);C=(c0,c1)
def cross(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
h1=(x0-y0)*(b0-c0)+(x1-y1)*(b1-c1)
h2=(x0-c0)*(y0-b0)+(x1-c1)*(y1-b1)
Dl=cross(X,Y,Bp)
lx=cross(C,Y,Bp); ly=cross(X,C,Bp); lb=cross(X,Y,C)
R=sp.expand(f(C)*Dl-lx*f(X)-ly*f(Y)-lb*f(Bp))
print("R has D,E,F?", [sp.expand(R).coeff(s) for s in (D,E,Fc)].count(0))
vars8=[x0,x1,y0,y1,b0,b1,c0,c1]
mons=[sp.Integer(1)]+vars8+[a*b for a,b in itertools.combinations_with_replacement(vars8,2)]
unk=[]; 
def gen(name):
    cs=sp.symbols(name+'0:%d'%len(mons)); unk.extend(cs); return sum(c*m for c,m in zip(cs,mons))
m1=A*gen('p')+B*gen('q'); m2=A*gen('r')+B*gen('s')
eq=sp.Poly(sp.expand(R-m1*h1-m2*h2),*(vars8+[A,B]))
sol=sp.solve(eq.coeffs(),unk,dict=True)
print(len(sol))
s=sol[0]
M1=sp.factor(m1.subs(s).subs({u:0 for u in unk})); M2=sp.factor(m2.subs(s).subs({u:0 for u in unk}))
print("check", sp.expand(R-M1*h1-M2*h2))
print("M1 =",sp.expand(M1)); print("M2 =",sp.expand(M2))

