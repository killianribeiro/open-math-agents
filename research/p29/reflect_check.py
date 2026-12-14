import sympy as sp, random
x0,x1,y0,y1,b0,b1,A,B = sp.symbols('x0 x1 y0 y1 b0 b1 A B')
def rcq(p): return A*(p[0]**2-p[1]**2)+2*B*p[0]*p[1]
X=(x0,x1); Y=(y0,y1); Bp=(b0,b1)
D,E,F = sp.symbols('D E F')
sol = sp.solve([rcq(P)+D*P[0]+E*P[1]+F for P in (X,Y,Bp)],[D,E,F],dict=True)[0]
# orthocentre c of x y b: (c-x).(y-b)=0? use labelling: xy ⟂ bc, xc ⟂ yb
c0,c1=sp.symbols('c0 c1')
sc = sp.solve([(x0-y0)*(b0-c0)+(x1-y1)*(b1-c1), (x0-c0)*(y0-b0)+(x1-c1)*(y1-b1)],[c0,c1],dict=True)[0]
Dv,Ev,Fv = sol[D],sol[E],sol[F]
den=A**2+B**2
xs0 = -(A*Dv+B*Ev)/den - x0
xs1 = (A*Ev-B*Dv)/den - x1
def cd(p,q,r,s):
    return sp.Matrix([[t[0]**2+t[1]**2,t[0],t[1],1] for t in (p,q,r,s)]).det()
C=(sc[c0],sc[c1])
# numeric test first
for _ in range(3):
    sub={v:sp.Rational(random.randint(-20,20),random.randint(1,7)) for v in (x0,x1,y0,y1,b0,b1,A,B)}
    val = cd(Y,Bp,C,(xs0,xs1)).subs(sub)
    conicc = (rcq(C)+Dv*C[0]+Ev*C[1]+Fv).subs(sub)
    print('concyc det', sp.nsimplify(val), 'conic at c', sp.simplify(conicc))
