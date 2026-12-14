cd /workspace/p32-erdos827/research/p32
run(){ it=$1; shift; for s in 11 12 13 14; do echo "$* it$it seed$s: $(timeout 400 /tmp/p32parsa 37 $it 3 $s $* | tr '\n' ' ')"; done; }
run 20000000 3 3 3 3 3
run 20000000 3 3 3 3 3 3
run 20000000 3 3 3 3 3 2
run 20000000 3 3 3 3 2 2
run 20000000 4 3 3 3 3
run 20000000 4 4 3 3
run 20000000 5 3 3 3
