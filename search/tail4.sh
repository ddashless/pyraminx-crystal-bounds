#!/bin/bash
# better tail for the chain that ends 3fd5b400fffff 3fd5f5e1fffff all
L=3fd5f5e1fffff; S=3fd5b400fffff; A=3ffffffffffff
[ -e V/old_depth_$L ] || mv V/depth_$L V/old_depth_$L
[ -e V/depth_$L ] || { ./relax $L $A V/old_depth_$L V/depth_$L 1500; }
[ -e D4/raw_$S ] || CAPL=100 WORK=3e11 ./vjoin3 $S $L $A - D4/raw_$S 1200 80
[ -e D4/$S ] || ./relax $S $L D4/raw_$S D4/$S 1500
echo TAILDONE
