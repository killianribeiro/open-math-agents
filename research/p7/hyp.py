from mcount import *
import sys
random.seed(2)
def hpts(ts, rot=0.0, shift=0j, s=1.0):
    return [ (complex(t,1/t)*s)*cmath.exp(1j*rot)+shift for t in ts]
def test(name,X):
    print(name, len(X), "gp",gp(X), "M",Mcount(X)); sys.stdout.flush()
# 12 random on one hyperbola
ts=[random.uniform(0.2,5)*random.choice([1,-1]) for _ in range(12)]
test("12 rand on H", hpts(ts))
# 12 symmetric (6 pairs)
ts=[random.uniform(0.2,5) for _ in range(6)]; ts=ts+[-t for t in ts]
test("6 sym pairs on H", hpts(ts))
# geometric progression
ts=[1.37**k for k in range(-6,6)]
test("12 geometric on H", hpts(ts))
ts=[1.37**k for k in range(-6,6)]; ts=ts+[-t for t in ts]
test("24 geometric sym on H", hpts(ts))
# 24 sym + 13 on second hyperbola (6 pairs + 1)
ts=[random.uniform(0.2,5) for _ in range(12)]; ts=ts+[-t for t in ts]
t2=[random.uniform(0.2,4) for _ in range(6)]; t2=t2+[-t for t in t2]+[2.2]
X=hpts(ts)+hpts(t2,rot=0.7,shift=complex(0.4,-0.3),s=1.3)
test("24sym+13 H2", X)
# concentric same centre different rotation
X=hpts(ts)+hpts(t2,rot=0.7,shift=0,s=1.3)
test("24sym+13 H2 concentric", X)
