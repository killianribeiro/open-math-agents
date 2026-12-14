
import sympy as sp
a0,a1,p0,p1,q0,q1=sp.symbols('a0 a1 p0 p1 q0 q1')
def cr(a,x,y): return (x[0]-a[0])*(y[1]-a[1])-(x[1]-a[1])*(y[0]-a[0])
def d2(u,v): return (u[0]-v[0])**2+(u[1]-v[1])**2
def N(a,x,y): return d2(a,y)*d2(x,y)*d2(a,x)
a=(a0,a1);p=(p0,p1);q=(q0,q1);ps=(-p0,-p1)
G=sp.expand(cr(a,p,q)**2*N(a,ps,q)-cr(a,ps,q)**2*N(a,p,q))
al=lambda z:z[0]**2-z[1]**2; be=lambda z:2*z[0]*z[1]
al1=al(a)-al(p); be1=be(a)-be(p); al2=al(q)-al(p); be2=be(q)-be(p)
Dl=sp.expand(al1*be2-al2*be1)
print('Delta factors',sp.factor(Dl))
Q,Rm=sp.div(G,Dl,a0,a1,p0,p1,q0,q1)
print('remainder zero?',sp.expand(Rm)==0)
print('G factor', sp.factor(G))
