#!/bin/bash
# try a 4th class >= 19 at D >= 250 (general position, not poor-checked)
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq 400 1 500); do for d in 45 60 70; do
 /workspace/p15-venv/bin/python thirdN.py third_s7_d50.npy $s $d 250 1e-8 900 300 3 four > f4_s${s}_d${d}.log 2>&1
 grep final f4_s${s}_d${d}.log
 rm -f four_s${s}_d${d}.npy.keep
done; done
