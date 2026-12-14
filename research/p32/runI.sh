cd /workspace/p32-erdos827/research/p32
B=/tmp/p32parsa2
for s in 1 2 3 4; do for b in "0,1,2 0,1,2 0,1,2 0,1,2 0,1,2 0,1,2 0,1,2" "0,1,2,3 0,1,2,3 0,1,2,3 0,1,2,3"; do echo "[$b] s$s: $(timeout 500 $B 37 40000000 4 $s $b | tr '\n' ' ')"; done; done > sa_runsI.log 2>&1
