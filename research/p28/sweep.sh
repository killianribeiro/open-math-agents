#!/bin/bash
# worker $1 : sweep seeds/drops until a run reaches three classes >= 19 with D >= 250
cd /workspace/w20-erdos827/research/p28
export OMP_NUM_THREADS=1
for s in $(seq $1 2 400); do
  for d in 50 56 62; do
    out=sw_s${s}_d${d}.log
    /workspace/p15-venv/bin/python third.py ${2:-../p24/mb_cont_7.npy} $s $d 250 1e-8 900 250 > $out 2>&1
    if grep -q "final top \[[0-9]*, 19\|final top \[[0-9]*, [2-3][0-9], 19\|final top \[[0-9]*, [2-3][0-9], [2-3][0-9]" $out; then echo FOUND $out >> found.txt; fi
    rm -f third_s${s}_d${d}.npy.tmp
  done
done
