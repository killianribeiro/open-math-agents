#!/bin/bash
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq 100 1 200); do for d in 10 25 40; do
 /workspace/p15-venv/bin/python third.py third_s4_d50.npy $s $d 250 1e-8 600 300 > ct_s${s}_d${d}.log 2>&1
 grep final ct_s${s}_d${d}.log
done; done
