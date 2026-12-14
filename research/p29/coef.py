import sympy as sp
P0,P1,Q0,Q1,R0,R1,S0,S1,V0,V1=sp.symbols('P0 P1 Q0 Q1 R0 R1 S0 S1 V0 V1')
T=(Q0-P0)*(R1-P1)-(Q1-P1)*(R0-P0)
e1=V0*(P0-Q0)+V1*(P1-Q1); e2=V0*(R0-S0)+V1*(R1-S1); m0=P0+Q0-R0-S0; m1=P1+Q1-R1-S1
for goal in (V0*T, V1*T):
    # ansatz: linear coefficients
    cs=sp.symbols('c0:40')
    mons=[P0,P1,Q0,Q1,R0,R1,S0,S1,V0,V1]
    def lin(off): return sum(cs[off+i]*mons[i] for i in range(10))
    a1=lin(0); a2=lin(10)
    # m0,m1 need quadratic coeffs: use general quadratic in mons
    q1s=sp.symbols('d0:55'); q2s=sp.symbols('f0:55')
    quad=[mons[i]*mons[j] for i in range(10) for j in range(i,10)]
    b1=sum(q1s[i]*quad[i] for i in range(55)); b2=sum(q2s[i]*quad[i] for i in range(55))
    expr=sp.expand(goal-(a1*e1+a2*e2+b1*m0+b2*m1))
    eqs=sp.Poly(expr,*mons).coeffs()
    sol=sp.solve(eqs, list(cs[:20])+list(q1s)+list(q2s), dict=True)[0]
    f=lambda e: sp.factor(e.subs(sol).subs({s:0 for s in list(cs)+list(q1s)+list(q2s)}))
    print('a1=',f(a1),' a2=',f(a2),' b1=',f(b1),' b2=',f(b2))
