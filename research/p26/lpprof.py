# exact integer DP: max sum f(k,d) with f=k(k-12)^+ + 21 d over classes, sum k = 630, sum d = D exactly; with backtracking
import sys
E=630; Dm=612; NEG=-10**9
types=[(k,d) for k in range(1,37) for d in range(max(0,2*k-36),k+1) if not (d==k and k<3)]
def val(k,d): return k*max(k-12,0)+21*d
import array
dp=[[NEG]*(Dm+1) for _ in range(E+1)]; ch=[[None]*(Dm+1) for _ in range(E+1)]
dp[0][0]=0
for e in range(1,E+1):
  row=dp[e]; crow=ch[e]
  for (k,d) in types:
    if k>e: continue
    src=dp[e-k]; v=val(k,d)
    for D in range(d,Dm+1):
      s=src[D-d]
      if s>NEG and s+v>row[D]: row[D]=s+v; crow[D]=(k,d)
def prof(D):
  e=E; out=[]
  while e>0:
    k,d=ch[e][D]; out.append((k,d)); e-=k; D-=d
  return sorted(out,reverse=True)
for D in [249,250,251,260,300,322,334]:
  best=max(range(D+1),key=lambda x:dp[E][x])
  p=prof(best); big=[x for x in p if x[0]>12]
  print(D,'maxL',dp[E][best],'atD',best,'big classes',big,'#small',len(p)-len(big), 'smallsum', sum(x[0] for x in p if x[0]<=12), 'small d', sum(x[1] for x in p if x[0]<=12))
