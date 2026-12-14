#!/bin/bash
# maximise G = 18*N19 + 21*D at D >= 250 (general position)
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq 600 1 700); do for d in 0 30 50; do
 /workspace/p15-venv/bin/python gmax.py third_s7_d50.npy $s $d 250 1e-8 900 300 3 gmax 36 > gm_s${s}_d${d}.log 2>&1
 grep final gm_s${s}_d${d}.log
done; done
