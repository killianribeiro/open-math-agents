import sympy as sp, time
z=sp.symbols('z1:5'); Z=[sp.Integer(1)]+list(z)
def f(k): return Z[k%5]+Z[(k+1)%5]-Z[(k+3)%5]
def fb(k): return 1/Z[k%5]+1/Z[(k+1)%5]-1/Z[(k+3)%5]
N=[sp.expand(f(k)*fb(k)) for k in range(5)]
eqs=[sp.numer(sp.together(N[k]-N[0])) for k in range(1,5)]
eqs=[sp.expand(e) for e in eqs]
for e in eqs: print(sp.factor(e))
t=time.time()
G=sp.groebner(eqs,*z,order='grevlex')
print('groebner',time.time()-t,len(G.exprs))
print('dim test', G.is_zero_dimensional)
