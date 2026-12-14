#!/bin/bash
# poor-case growers from both poor-valid D>=250 sets, many seeds
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq 11 1 200); do for f in Y_cs3450.npy ../p24/D322_poor_valid_mid3409_Y.npy; do
 b=$(basename $f .npy)
 /workspace/p15-venv/bin/python poorN.py $f $s 0 250 1e-8 600 120 1 poor_${b} 1 > pr2_${b}_s${s}.log 2>&1
 echo $b s$s; grep "merge\|final" pr2_${b}_s${s}.log | tail -2
done; done
