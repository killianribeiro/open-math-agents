# P26's lp_bigcap DP (max L over class profiles with <= B classes of size >= K, D <= Dcap), more caps
import sys
sys.argv=[sys.argv[0]]
exec(open('../p26/lp_bigcap.py').read().split('for K,B,Dc in')[0])
for K,B,Dc in [(19,3,400),(19,3,334),(19,4,334),(19,4,400),(19,3,612),(19,4,612)]:
    m=run(K,B,Dc); print('K',K,'B',B,'Dcap',Dc,'maxL',m,'H3 closes' if m<=13481 else 'NOT enough',flush=True)
