import sympy as sp, sys, itertools
def analyse(n,s):
    z=sp.symbols('z1:%d'%n); Z=[sp.Integer(1)]+list(z)
    sig=[(s*i)%n for i in range(n)]
    def A(j,conj=False):
        tot=0
        for i in range(n):
            k=sig[(j+i)%n]; sg=(-1)**i
            for kk in (k,(k+1)%n): tot+=sg*(1/Z[kk] if conj else Z[kk])
        return tot
    N=[sp.expand(A(j)*A(j,True)) for j in range(n)]
    print('n',n,'step',s,'order',sig)
    print(' A_0 =',sp.expand(A(0)))
    for j in range(1,n):
        e=sp.factor(sp.together(N[j]-N[0]))
        print('  N%d-N0:'%j, e if len(str(e))<300 else str(e)[:300]+'...')
for n,s in [(5,2),(7,2),(7,3),(9,2),(9,4)]: analyse(n,s)
