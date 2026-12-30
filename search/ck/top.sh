WK="WORK=6e10 k k k k k k k k" PLAIN=0 ./ck/run2.sh c1.txt D4 >> ck/log2 2>&1; tail -4 ck/log2
CAPS="200 155 3000 377 791 1891 2721 1300" CAPL=1000000 ./down2 c1.txt D4 200 5 T/sol124.txt; python3 replay.py T/sol124.txt | tail -3
