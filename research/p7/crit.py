import random, cmath, math
def R(a,b,c):
    A=abs((b-a).real*(c-a).imag-(b-a).imag*(c-a).real)/2
    return abs(a-b)*abs(b-c)*abs(c-a)/(4*A)
# build mirror pair: b,c,x random; y on reflection of circle(b,c,x) across bc
bad=0
for t in range(2000):
    b,c,x=[complex(random.uniform(-3,3),random.uniform(-3,3)) for _ in range(3)]
    # circumcentre
    d=2*(b.real*(c.imag-x.imag)+c.real*(x.imag-b.imag)+x.real*(b.imag-c.imag))
    ux=((abs(b)**2)*(c.imag-x.imag)+(abs(c)**2)*(x.imag-b.imag)+(abs(x)**2)*(b.imag-c.imag))/d
    uy=((abs(b)**2)*(x.real-c.real)+(abs(c)**2)*(b.real-x.real)+(abs(x)**2)*(c.real-b.real))/d
    o=complex(ux,uy); r=abs(o-b)
    # reflect o across line bc
    u=(c-b)/abs(c-b); o2=b+u*((o-b)/u).conjugate()
    y=o2+r*cmath.exp(1j*random.uniform(0,6.28))
    assert abs(R(b,c,y)-R(b,c,x))<1e-6*R(b,c,x)
    v=((b-x)*(b-y)*((c-x)*(c-y)).conjugate())
    if abs(v.imag)>1e-7*abs(v): bad+=1
print("criterion failures",bad)
# converse: random b,c,x,y with Im=0 -> equal radii?
bad2=0
for t in range(2000):
    b,c,x=[complex(random.uniform(-3,3),random.uniform(-3,3)) for _ in range(3)]
    # find y: solve Im[(b-x)(b-y)conj((c-x)(c-y))]=0 along a random line by bisection
    p=complex(random.uniform(-3,3),random.uniform(-3,3)); q=cmath.exp(1j*random.uniform(0,6.28))
    f=lambda s: ((b-x)*(b-(p+s*q))*((c-x)*(c-(p+s*q))).conjugate()).imag
    lo,hi=-10,10
    if f(lo)*f(hi)>0: continue
    for _ in range(200):
        mid=(lo+hi)/2
        if f(lo)*f(mid)<=0: hi=mid
        else: lo=mid
    y=p+lo*q
    if abs(R(b,c,y)-R(b,c,x))>1e-5*R(b,c,x): bad2+=1
print("converse failures",bad2)
