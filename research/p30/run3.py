import numpy as np, sys, importlib.util
sys.path.insert(0, '/workspace/w20-erdos827/research/p30')
from build30 import random_instance
from cen30 import *
spec = importlib.util.spec_from_file_location('l17','/workspace/w20-erdos827/research/p17/lib.py'); l17 = importlib.util.module_from_spec(spec); spec.loader.exec_module(l17)
ks = [int(x) for x in sys.argv[1].split(',')]; N = int(sys.argv[2]); seed = int(sys.argv[3])
rng = np.random.default_rng(seed); n = 36; tag = '_'.join(map(str, ks)); good = 0
for s in range(N):
    Y, rhos, edges, cls = random_instance(ks, rng)
    paths = []
    for c in range(len(ks)):
        e = edges[cls == c]; seq = [int(e[0,0])] + [int(x) for x in e[:,1]]
        paths.append((seq, False))
    M = Model(n, paths, rhos); z = M.init_from_points(Y)
    F0, _ = M.resjac(z)
    z, t = homotopy(M, z); z, nr = newton(M, z)
    Y2 = M.points(z)
    if nr < 1e-12:
        s1, q1 = gp(Y2); L, EX, D, det = l17.value(Y2, tol=1e-9, ret=True)
        big = sorted([k for k, d in det if k >= 13], reverse=True)
        g = s1 > 1e-6 and q1 > 1e-7
        print(s, 'init %.1e'%np.abs(F0).max(), 'gp %.2e %.2e'%(s1, q1), 'L', L, 'EX', EX, 'D', D, 'big', big, 'GOOD' if g else '', flush=True)
        if g: good += 1; np.save(f'/workspace/w20-erdos827/research/p30/g_{tag}_{seed}_{s}.npy', Y2)
    else: print(s, 'noconv %.1e t %.4f'%(nr, t), flush=True)
print('good', good, 'of', N)
