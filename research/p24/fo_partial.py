# experiments: rank / forced degeneracies for partial (arc) retention near the 36-gon
from fo24 import *
G,Q=build_G()
print('G',G.shape,flush=True)
def report(name,S):
    R=rows_for(S); N=nullspace(R)
    imp=implied(N); Lsum=sum(Lgroup(g) for g in imp.values())
    f=forced(G,N)
    print('%-40s eqs=%3d rank=%3d nullity=%2d free=%3d forced_quads=%s implied-L=%d sizes=%s'%(name,len(R),72-N.shape[1],N.shape[1],len(R)-(72-N.shape[1]),f,Lsum,[len(imp[s]) for s in range(1,18)]),flush=True)
for s in (1,2,5,9,17):
    report('full class %d'%s,[arc(s,0,36)])
for L_ in (35,30,24,18,12):
    report('arc class1 len %d'%L_,[arc(1,0,L_)])
# arcs in all classes
for L_ in (4,6,9,12,18):
    report('arcs len %d in all 17 classes'%L_,[arc(s,0,L_) for s in range(1,18)])
for L_ in (6,12,18,24,30):
    report('arcs len %d classes 1,2'%L_,[arc(1,0,L_),arc(2,0,L_)])
    report('arcs len %d odd classes'%L_,[arc(s,0,L_) for s in range(1,18,2)])
report('full 1 + full 2',[arc(1,0,36),arc(2,0,36)])
report('full 1 + arc2 18',[arc(1,0,36),arc(2,0,18)])
report('full 1 + full 3',[arc(1,0,36),arc(3,0,36)])
report('odd 9 full',[arc(s,0,36) for s in range(1,18,2)])
# half-polygon style: chords within the 18 even vertices (an 18-gon) for steps 2,4,..
ev=[[E(2*t,2*t+s) for t in range(18)] for s in range(2,18,2)]
report('even 18-gon all its classes',ev)
