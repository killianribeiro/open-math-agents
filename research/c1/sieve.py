# Residue sieve for H2 of CollatzConjecture...R2.H2.R1.H3.R2.H2.R1
# n odd, x=(3n+1)/2; n mod 2^k fixes x mod 2^(k-1) hence shortcut parities T^j(x), j<k-1.
# Standard-step prefix ending after j shortcut steps with o odd ones: m=j+o, #even=j.
# Condition 27m+10<=44*#even  <=>  27*o+10 <= 17*j.
import sys
WL=[27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255,283,303,319,327,359,383,411,415,447,463,479,487,495,511,539,543,559,603,615,623,639,667,671,679,703,719,743,751,763,767,795,799,831,839,859,871,879,895,927,935,959,991,1007,1019,1023]
BL=set([231,383,463,615,879,935,1019,1087,1231,1435,1647,1703,1787,1823,1855,2031,2203,2239,2351,2587,2591,2907,2975,3119,3143,3295,3559,3675,3911,4063])
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 30
# start classes mod 4096
start=[r for r in range(4096) if r%1024 in WL and r not in BL]
# state for class n = r mod 2^k: we track y = T^j(x) as affine in t: x(t) = a + b t with b=3*2^(k-1)... use symbolic: 
# simpler: track (k, r) and recompute parity vector of x from representative r (valid for first k-1 steps).
def closes(r,k):
    x=(3*r+1)//2; o=0
    for j in range(1,k):  # after j shortcut steps, j<=k-1
        if x%2: x=(3*x+1)//2; o+=1
        else: x//=2
        if 27*o+10<=17*j: return j
    return None
surv={12:[r for r in start if closes(r,12) is None]}
print("start classes mod 4096:",len(start),"survivors at k=12:",len(surv[12]))
cur=surv[12]
for k in range(13,KMAX+1):
    nxt=[]
    for r in cur:
        for s in (r, r+(1<<(k-1))):
            if closes(s,k) is None: nxt.append(s)
    cur=nxt
    print(k, len(cur), "density %.3e"%(len(cur)/2**k), "has -1:", ((1<<k)-1) in cur, flush=True)
    if k==15: open('/workspace/c-collatz/research/c1/surv_mod32768.txt','w').write(' '.join(map(str,sorted(cur))))
