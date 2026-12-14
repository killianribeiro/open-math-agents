
import random,json,sys
n=int(sys.argv[1]); rnd=random.Random(int(sys.argv[2]))
def ed(o,closed): 
    m=len(o) if closed else len(o)-1
    return [(min(o[i],o[(i+1)%len(o)]),max(o[i],o[(i+1)%len(o)])) for i in range(m)]
used=set(ed(list(range(n)),True)); out=[]
for k in range(2):
    while True:
        o=rnd.sample(range(n),n)
        if not used.intersection(ed(o,False)): break
    used|=set(ed(o,False)); out.append(o)
print(json.dumps(out))