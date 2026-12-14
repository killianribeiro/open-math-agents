cd /workspace/p32-erdos827/research/p32
/tmp/p32parsa 37 6000000 3 1 3 3 3 3 3 > best883.txt
for s in $(seq 21 60); do echo "35 s$s: $(/tmp/p32parsa 37 40000000 4 $s 3 3 3 3 3 | tr '\n' ' ')"; done > sa_runsC.log 2>&1
