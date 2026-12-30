#!/bin/bash
# drive.sh chainfile dir budget : link stages from the solved end upwards; resumable
C=($(cat $1)); D=$2; n=${#C[@]}; mkdir -p $D V
for ((i=n-3;i>=0;i--)); do S=${C[i]};M=${C[i+1]};E=${C[i+2]}
 [ -e $D/$S ] && continue
 if [ $((i+2)) = $((n-1)) ]; then V=-; else V=$D/$M; fi
 for t in ${TR:-60}; do ./${VJ:-vjoin} $S $M $E $V $D/$S $3 $t >> $D/log 2>&1 && break; done
 [ -e $D/$S ] || { echo "FAILED $S" >> $D/log; exit 1; }
done
echo ALLDONE >> $D/log
