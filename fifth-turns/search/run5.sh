#!/bin/bash
# fifth turns: same chain as c1.txt, resumable; the first three stages are linked by hand afterwards (KF)
L=3fd5f5e1fffff; S=3fd5b400fffff; A=3ffffffffffff
[ -e V/old_depth_$L ] || { CAP=100 CAPL=1561 ./vjoin $S $L $A - D/none 1 1 1e-9; mv V/depth_$L V/old_depth_$L; }
[ -e V/depth_$L ] || ./relax $L $A V/old_depth_$L V/depth_$L 1200
[ -e D/raw_$S ] || CAPL=100 WORK=3e11 ./vjoin $S $L $A - D/raw_$S 1200 60
[ -e D/$S ] || ./relax $S $L D/raw_$S D/$S 1500
VJ=vjoin WORK=1e11 ./drive.sh cT.txt D 1200 || exit 1
sed 's/.* 2ad00000fc000/2ad00000fc000/' c1.txt > c1u.txt
VJ=vjoin WORK=6e10 ./drive.sh c1u.txt D 300
echo RUN5DONE
