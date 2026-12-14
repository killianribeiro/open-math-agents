# P34: linear-combination coefficients for conic centre-symmetry (sympy)
import sympy as sp
A,B,D,E,F,s0,s1,p0,p1=sp.symbols('A B D E F s0 s1 p0 p1')
K=A**2+B**2
Q=lambda u,v: A*(u**2-v**2)+2*B*u*v+D*u+E*v+F
diff=sp.expand(K*(Q(s0-p0,s1-p1)-Q(p0,p1)))
e0=K*s0+A*D+B*E; e1=K*s1-(A*E-B*D)
q,r=sp.reduced(diff,[e0,e1],D,E,order='lex')
print('rem',sp.factor(r)); print('c0',sp.factor(q[0])); print('c1',sp.factor(q[1]))
print(sp.expand(diff-q[0]*e0-q[1]*e1-r))
