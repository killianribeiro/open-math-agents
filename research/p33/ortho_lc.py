import sympy as sp
a0,a1,h0,h1,q0,q1,r0,r1=sp.symbols('a0 a1 h0 h1 q0 q1 r0 r1')  # q = q1 point, r = q2 point
P=(a0-h0,a1-h1); Q=(q0-h0,q1-h1); G=(a0-r0,a1-r1); Dd=(q0-r0,q1-r1)
s0=P[0]*Q[0]+P[1]*Q[1]; s1=P[1]*Q[0]-P[0]*Q[1]      # s = P conj Q
u0=G[0]*Dd[0]+G[1]*Dd[1]; u1=G[1]*Dd[0]-G[0]*Dd[1]  # u = G conj Dd
target=sp.expand(s0*u1+s1*u0)                       # Im(s u)
e1=sp.expand((h0-a0)*(r0-q0)+(h1-a1)*(r1-q1))       # (h-a).(q2-q1)=0
e2=sp.expand((h0-q0)*(r0-a0)+(h1-q1)*(r1-a1))       # (h-q1).(q2-a)=0
c1,c2=sp.symbols('c1 c2')
# try polynomial coefficients of degree <=2 via ansatz from groebner reduce
Gb=sp.groebner([e1,e2],h0,h1,order='lex')
q,rem=sp.reduced(target,list(Gb.exprs),h0,h1,order='lex')
print('remainder',sp.simplify(rem))
# express in e1,e2 directly: solve with generic quadratic multipliers
mons=[m for m in sp.itermonomials([a0,a1,h0,h1,q0,q1,r0,r1],2)]
A=sp.symbols('A0:%d'%len(mons)); B=sp.symbols('B0:%d'%len(mons))
C1=sum(x*m for x,m in zip(A,mons)); C2=sum(x*m for x,m in zip(B,mons))
expr=sp.expand(target-C1*e1-C2*e2)
eqs=sp.Poly(expr,a0,a1,h0,h1,q0,q1,r0,r1).coeffs()
sol=sp.solve(eqs,A+B,dict=True)
s=sol[0]
C1s=sp.factor(C1.subs(s).subs({x:0 for x in A+B})); C2s=sp.factor(C2.subs(s).subs({x:0 for x in A+B}))
print('C1 =',C1s); print('C2 =',C2s)
print('check',sp.expand(target-C1s*e1-C2s*e2))
