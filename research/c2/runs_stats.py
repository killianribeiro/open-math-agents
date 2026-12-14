
L=[27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
X=set([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063])
cls=[r for r in range(4096) if r%1024 in L and r not in X]
print("classes mod 4096:",len(cls))
def nu2(x):
  c=0
  while x%2==0: x//=2; c+=1
  return c
# first-run payoff per class mod 2^K: determined if k and v determined
K=24; M=1<<K
import collections
stat=collections.Counter(); und=[]
for r in cls:
  # sample representatives to see k, v distribution for class r mod 4096
  pass
# exact: k = nu2(r+1) determined if < 12
for r in cls:
  k=nu2(r+1)
  stat[k]+=1
print("k distribution over 4096-classes:",sorted(stat.items()))
# fraction of n (density) satisfying 10k<=17v within allowed classes, estimated over n in [32768, 32768+2^22)
import random
tot=0;ok=0;byk=collections.Counter();okk=collections.Counter()
for n in range(32768, 32768+(1<<21)):
  if n%4096 in cls and n%3!=2:
    tot+=1
    k=nu2(n+1); w=(n+1)>>k; v=nu2(3**k*w-1)
    byk[k]+=1
    if 10*k<=17*v: ok+=1; okk[k]+=1
print("density first-run payoff:",ok,tot,ok/tot)
print({k:(okk[k],byk[k]) for k in sorted(byk)})
# residue 27 mod 4096 analysis
for r in [27, 27+1024, 27+2048, 27+3072]:
  print(r, r in cls, nu2(r+1))
