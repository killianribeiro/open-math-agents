# Prover 29: lower-bound construction for #orth under the conic cap.
# Several members of the pencil of rectangular conics through ONE orthocentric 4-set Q0, each
# grown by orthocentre closure (stays on the member) up to 12 points (Q0 + 8). Exact Fractions.
import itertools, random, sys, json
from fractions import Fraction as Fr
sys.path.insert(0, '../p27')
from orthgreedy_lib import orthoc, col, cyc

def is_orth(Q):
    a,b,c,d = Q
    h = orthoc(a,b,c)
    return h == d
def count_orth(S):
    n=0
    for Q in itertools.combinations(S,4):
        a,b,c,d=Q
        if orthoc(a,b,c)==d or orthoc(a,b,d)==c or orthoc(a,c,d)==b or orthoc(b,c,d)==a: n+=1
    return n
def ok_add(S,p):
    if p in S: return False
    for q,r in itertools.combinations(S,2):
        if col(p,q,r): return False
    for q,r,s in itertools.combinations(S,3):
        if cyc(p,q,r,s): return False
    return True

def run(seed, members=4, per=12, maxden=2**20):
    rnd = random.Random(seed)
    Q0 = [(Fr(-1),Fr(0)),(Fr(1),Fr(0)),(Fr(0),Fr(2)),(Fr(0),Fr(1,2))]
    X = list(Q0)
    groups = []
    for m in range(members):
        # extra point p determines the member
        for _ in range(200):
            p = (Fr(rnd.randint(-9,9), rnd.randint(1,5)), Fr(rnd.randint(-9,9), rnd.randint(1,5)))
            if p[0]!=0 and p[1]!=0 and ok_add(X,p): break
        X.append(p); G = list(Q0)+[p]
        while len(G) < per and len(X) < 37:
            best=None
            cands={}
            for t in itertools.combinations(G,3):
                h = orthoc(*t)
                if h is None or h in X: continue
                if max(h[0].denominator,h[1].denominator,abs(h[0].numerator),abs(h[1].numerator))>maxden: continue
                cands[h]=cands.get(h,0)+1
            for h,c in sorted(cands.items(), key=lambda kv:-kv[1]):
                if ok_add(X,h): best=h; break
            if best is None: break
            X.append(best); G.append(best)
        groups.append(G)
        if len(X)>=37: break
    return X, groups

if __name__=='__main__':
    seed=int(sys.argv[1]); members=int(sys.argv[2]); per=int(sys.argv[3])
    X,groups=run(seed,members,per)
    print('n',len(X),'group sizes',[len(g) for g in groups])
    print('orth total',count_orth(X),'per group',[count_orth(g) for g in groups])
    json.dump([[str(c) for c in p] for p in X], open(f'pencil_{seed}_{members}_{per}.json','w'))
