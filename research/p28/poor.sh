#!/bin/bash
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq $1 2 400); do for d in 0 20 40; do for sg in 0 1; do
 /workspace/p15-venv/bin/python poorN.py ../p24/D322_poor_valid_mid3409_Y.npy $s $d 250 1e-8 1200 150 3 poor_sg$sg $sg > pr_s${s}_d${d}_sg${sg}.log 2>&1
 echo s$s d$d sg$sg; grep final pr_s${s}_d${d}_sg${sg}.log
done; done; done
