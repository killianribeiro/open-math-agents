cd /workspace/p32-erdos827/research/p32
run(){ for s in 1 2 3; do echo "$* seed$s: $(timeout 150 /tmp/p32parsa 37 6000000 3 $s $* | head -1)"; done; }
run 3 3 3 3
run 3 3 3 3 3
run 3 2 2 2 2 2
run 3 3 2 2 2 2
run 4 4 4
run 4 2 2 2 2
run 5 5 5
run 4 4 2 2
