
import sys, time
INF = 10**9
CAP = int(sys.argv[1]) if len(sys.argv)>1 else 64
def cert(M, r, maxback=40):
    A, B = M, r; c = 0; f = 0
    while True:
        if c < 0: return ('direct', f)
        stack = [(A, B, 0, INF, 0)]; seen = set()
        while stack:
            a, d, tot, mn, dep = stack.pop()
            if (dep > 0 or f > 0) and a <= M and 0 < d < r and a % 3 == 0 and d % 3 != 0 and tot >= c and mn >= 0:
                return ('meet', f, a, d, dep)
            if dep >= maxback: continue
            na, nd = 2*a, 2*d
            if na <= CAP*M and (na, nd) not in seen:
                seen.add((na, nd)); stack.append((na, nd, tot-17, min(0, mn-17), dep+1))
            if (2*a) % 3 == 0 and (2*d - 1) % 3 == 0 and d >= 1:
                na, nd = 2*a//3, (2*d-1)//3
                if na % 2 == 0 and nd % 2 == 1 and (na, nd) not in seen:
                    seen.add((na, nd)); stack.append((na, nd, tot+10, min(0, mn+10), dep+1))
        if A % 2 == 1: return None
        if B % 2 == 0: A, B = A//2, B//2; c -= 17
        else: A, B = 3*(A//2), (3*B+1)//2; c += 10
        f += 1
H1 = [31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703, 751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351, 1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095, 2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719, 2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199, 3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931, 3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603]
H2 = [167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895, 2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911, 4091, 4127, 4199, 4379]
M = 4608
surv = [r for r in range(M) if r % 36 in (7,19,23,31) and cert(M, r) is None]
S = set(H1+H2)
print("k=9 survivors", len(surv), "PR list", len(S), "same", set(surv)==S, "extra", sorted(set(surv)-S)[:10], "missing", sorted(S-set(surv))[:10])
cur = surv
for k in range(10, 20):
    M2 = 2**k * 9
    t=time.time()
    nxt = []
    for r in cur:
        for r2 in (r, r + M2//2):
            if cert(M2, r2) is None: nxt.append(r2)
    tot = 2**k*9
    print("k=%d M=%d survivors %d density %.5f (%.1fs)" % (k, M2, len(nxt), len(nxt)/M2, time.time()-t), flush=True)
    cur = nxt
    if len(cur) > 400000: break

