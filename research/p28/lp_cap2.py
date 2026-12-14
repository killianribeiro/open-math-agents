# threshold Dcap for B classes >= 19 (P26 DP)
import sys
sys.argv=[sys.argv[0]]
exec(open('../p26/lp_bigcap.py').read().split('for K,B,Dc in')[0])
for B,lo,hi in [(4,334,400),(3,334,400),(5,300,334),(2,400,612)]:
    # largest Dcap with maxL <= 13481 (monotone in Dcap)
    while hi-lo>1:
        mid=(lo+hi)//2; m=run(19,B,mid)
        print(' B',B,'Dcap',mid,'maxL',m,flush=True)
        if m<=13481: lo=mid
        else: hi=mid
    print('B',B,'classes>=19: H3 closes iff D_a <=',lo,flush=True)
