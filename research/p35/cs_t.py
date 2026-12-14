
import numpy as np, itertools, sys, math
sys.path.insert(0,'/workspace/p35-erdos827/research/p35'); sys.path.insert(0,'/workspace/p35-erdos827/research/p10'); sys.path.insert(0,'/workspace/p35-erdos827/research/p6')
import t as T10
from fullcheck import float_decomp
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def zH1(u): return u+1j/u
def build():
    th=rng.uniform(0,np.pi); u1=rng.uniform(0.3,3)
    w1=zH1(u1)**2
    mu=-1j*np.exp(-1j*th); c=(mu*w1).real
    t=complex(rng.normal()*1.5, rng.normal()*1.5)
    H1u=[u1]; H2z=[]
    # H1H2 pairs about t
    us=np.linspace(0.5,2.5,9); f=lambda u: (mu*((2*t-zH1(u))**2)).real - c
    co=np.polyfit(us, us**2*np.array([f(u) for u in us]),4)
    for r in np.roots(co):
        if abs(r.imag)<1e-9 and abs(r.real)>0.05:
            u=r.real; p=zH1(u); q=2*t-p
            H1u.append(u); H2z.append(q)
    # H1H1 chord: u+v=2t0, uv=t0/t1
    if abs(t.imag)>1e-6:
        disc=t.real**2 - t.real/t.imag
        if disc>0:
            for u in (t.real+math.sqrt(disc), t.real-math.sqrt(disc)): H1u.append(u)
    # H2H2 chord
    mt=mu*t; den=(mu*np.conj(mt)**2).real
    rho2=((mu*t*t).real - c)*abs(mt)**2/den if abs(den)>1e-12 else -1
    if rho2>0:
        d=1j*math.sqrt(rho2)*np.conj(mt)/abs(mt)
        H2z += [t+d, t-d]
    # dedupe H1 pairs by w; fill to 12
    while len(H1u)<12: H1u.append(rng.uniform(0.2,4)*rng.choice([1,-1]))
    H1u=H1u[:12]
    while len(H2z)<6:
        w=w1+rng.normal()*3*np.exp(1j*th); H2z.append(np.sqrt(w))
    H2z=H2z[:6]
    P=[]
    for u in H1u: P += [zH1(u), -zH1(u)]
    for q in H2z: P += [q,-q]
    ws=w1+rng.normal()*3*np.exp(1j*th); P.append(np.sqrt(ws)*rng.choice([1,-1]))
    return np.array(P), t
best=0
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 50):
    P,t=build()
    if len(P)!=37: continue
    # distinctness / gp
    R=np.c_[P.real,P.imag]
    if np.min([abs(a-b) for a,b in itertools.combinations(P,2)])<1e-3: continue
    col,cyc,_=T10.gpvals(P)
    if col<1e-5 or cyc<1e-6: continue
    Qc,NZ=float_decomp(R)
    M=sum(Qc.values())
    if M>best or M>3460:
        mc,con=T10.mcf(R)
        h={}
        for k in Qc.values(): h[k]=h.get(k,0)+1
        print(trial,"M",M,"hist",h,"gp",col,cyc,"mcf",mc,"top",con[:3],"t",t,flush=True)
        if mc<=12 and M>best:
            best=M; np.save('/workspace/p35-erdos827/research/p35/cs_t_best_%s.npy'%sys.argv[1],P)
print("best",best)
