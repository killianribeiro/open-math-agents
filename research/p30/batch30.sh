#!/bin/bash
# usage: batch30.sh TAG START NT GOAL NSEEDS TPER [STARTFILE] -> repeated merge30 runs with varied GAPW; final lines in batch_TAG.log
cd /workspace/w20-erdos827/research/p30; mkdir -p tmp
TAG=$1; S0=$2; NT=$3; GOAL=$4; NS=$5; TP=$6; START=$7
[ -z "$START" ] && START=../p24/D322_poor_valid_mid3409_Y.npy
for ((s=S0; s<S0+NS; s++)); do
  GW=$(( (s*37 % 5 + 1) * 25 ))
  env OMP_NUM_THREADS=1 GAPW=$GW NT=$NT GOAL=$GOAL timeout $((TP+60)) /workspace/p15-venv/bin/python merge30.py $START $s $TP tmp/$TAG.$s.npy > tmp/$TAG.$s.log 2>&1
  echo "seed $s GAPW $GW: $(grep merge tmp/$TAG.$s.log | tail -1)" >> batch_$TAG.log
done
