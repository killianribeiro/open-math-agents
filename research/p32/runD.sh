cd /workspace/p32-erdos827/research/p32
for s in $(seq 21 40); do for b in "3 3 3 3 3 3" "4 4 3 3" "4 3 3 3 3" "3 3 3 3 2 2" "4 4 4 2"; do echo "$b s$s: $(/tmp/p32parsa 37 40000000 4 $s $b | tr '\n' ' ')"; done; done > sa_runsD.log 2>&1
