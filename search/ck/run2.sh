#!/bin/bash
# ck/run2.sh chain Vdir : checks every link from the solved end upwards, with values lowered by relax; resumable.
# WK: the WORK used for each stage's list (one per stage, k = keep the existing ck/gen file); PLAIN: number of first stages taken as plain maxima
C=($(cat $1)); n=${#C[@]}; w=($WK); PLAIN=${PLAIN:-0}
for ((i=n-2;i>=0;i--)); do S=${C[i]}; T=${C[i+1]}; [ -e ck/OK_$S ] && continue
 [ ${w[i]} = k ] || env ${w[i]} ./dumpgen $S $T > ck/gen_$S.txt
 V=$2/$S; H=$2/raw_$S; [ $i = $((n-2)) ] && { V=V/depth_$S; H=V/old_depth_$S; }
 if [ $i -ge $PLAIN ]; then ./ck/conv $S $T $V ck/V_$S || { echo FAILED conv $S; exit 1; }
  if [ -e $H ] && ! cmp -s $H $V; then ./ck/conv $S $T $H ck/H_$S || exit 1; ln -sf ../mac/$S.txt ck/rich_$S.txt; fi; a=1500; else a=plain; fi
 ./ck/chk2 $1 $i $a || { echo FAILED $S code $?; exit 1; }
 [ $a = plain ] && touch ck/OK_$S
 rm -f ck/V_$S ck/H_$S
done
echo ALLDONE
