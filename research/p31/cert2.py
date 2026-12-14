
import sympy as sp
a0,a1,p0,p1,q0,q1,A,B,D,E,F,x,y=sp.symbols('a0 a1 p0 p1 q0 q1 A B D E F x y')
def cr(a,xx,yy): return (xx[0]-a[0])*(yy[1]-a[1])-(xx[1]-a[1])*(yy[0]-a[0])
def d2(u,v): return (u[0]-v[0])**2+(u[1]-v[1])**2
def N(a,xx,yy): return d2(a,yy)*d2(xx,yy)*d2(a,xx)
a=(a0,a1);p=(p0,p1);q=(q0,q1);ps=(-p0,-p1)
G=sp.expand(cr(a,p,q)**2*N(a,ps,q)-cr(a,ps,q)**2*N(a,p,q))
al1=(a0**2-a1**2)-(p0**2-p1**2); be1=2*a0*a1-2*p0*p1; al2=(q0**2-q1**2)-(p0**2-p1**2); be2=2*q0*q1-2*p0*p1
Dl=sp.expand(al1*be2-al2*be1)
Q,Rm=sp.div(G,Dl,a0,a1,p0,p1,q0,q1); assert Rm==0
print('Q:',sp.factor(Q))
K=A**2+B**2
Phi=lambda X0,X1: A*(X0**2-X1**2)+2*B*X0*X1+D*X0+E*X1+F
tx=2*K*x+(A*D+B*E); ty=2*K*y-(A*E-B*D)
lhs=sp.expand(A*(tx**2-ty**2)+2*B*tx*ty)
C0=sp.expand(lhs-4*K**2*Phi(x,y))
print('C0 has x/y?', C0.has(x) or C0.has(y))
