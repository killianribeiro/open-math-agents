# Abstract bound on the RICH-conic part of M = sum_H p_H*C(n_H-2,2) (rectangular conics H with n_H>=13 points of X).
# Axioms used (all proved or standard): n_H<=24, p_H+q_H<=12 (cap), n=2p+q; two distinct conics share <=4 points of X
# (5 points in gp determine a conic); a 4-point share is an orthocentric Q (two rect. hyperbolas meet in an orthocentric
# system) and then Q contains <=1 symmetric pair of each conic (p29 refl_mem + p32 par_not_orth), so q_i>=2;
# Johnson/double count: sum_x C(d_x,2) = sum_{i<j} s_ij with sum_x d_x = sum n_i over 37 points.
import itertools, math
from functools import lru_cache
def C2(x): return x*(x-1)//2
def minC(N,v=37):
    a,b=divmod(N,v); return b*C2(a+1)+(v-b)*C2(a)
def f(n,q): # max p*C(n-2,2) with q>=qmin, parity
    best=-1
    for p in range(0,n//2+1):
        q2=n-2*p
        if q2<q or p+q2>12 or p<1: continue
        best=max(best,p*C2(n-2))
    return best
best={}
import sys
T=int(sys.argv[1]) if len(sys.argv)>1 else 13
for t in range(1,16):
    bt=(-1,None)
    for ns in itertools.combinations_with_replacement(range(24,T-1,-1),t):
        N=sum(ns); need=minC(N); pairs=C2(t)
        if need>4*pairs: continue
        # number of 4-shares needed k4: 3*(pairs-k4)+4*k4>=need
        k4=max(0,need-3*pairs)
        # conics touched by a 4-share lose: choose which conics get qmin=2; need a graph with k4 edges; minimal vertex cover cost
        # cheap valid upper bound: let the k4 edges touch the smallest-loss conics; edges on m vertices need C2(m)>=k4
        m=0
        while C2(m)<k4: m+=1
        if m>t: continue
        loss=sorted((f(n,0)-f(n,2) if f(n,2)>=0 else 10**9) for n in ns)
        val=sum(f(n,0) for n in ns)-sum(loss[:m]) if k4>0 else sum(f(n,0) for n in ns)
        if any(f(n,0)<0 for n in ns): continue
        if val>bt[0]: bt=(val,ns,need,k4)
    best[t]=bt; print(t,bt,flush=True)
    if bt[1] is None and t>3: break
print('max rich part bound:',max(v[0] for v in best.values()))
