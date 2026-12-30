# Pyraminx Crystal: at most 124 face turns

One move turns the layer of one face by any amount. This page is about our C++ programs. A stronger bound of 122 is proved in Lean, see [lean/README.md](lean/README.md). These programs have not reached the 122.

**Status.** Computer proof. All nine stages were searched in full, and all nine were confirmed by a second, separately written program. Nobody outside has reviewed it. The second program was written in the same project with the same AI system, so it is not an outside review.

## Argument

1. One corner is held still, which removes the 60 rotations of the whole puzzle. A turn of a face at this corner becomes the opposite turn of everything else.
2. The puzzle is solved in nine stages. Each stage brings more pieces home and keeps the earlier ones home. The stages are listed in `search/c1.txt`: each entry is the set of finished pieces as a hexadecimal mask, where bits 0 to 19 are the corners and bits 20 to 49 the edges.
3. The nine stage sizes multiply to exactly 30! x 20! x 2^27 x 3^19 / 60, the number of positions. So a position with all stages solved is the solved puzzle.
4. The stages use single turns that respect the finished pieces, and detours: sequences of at most 10 turns that leave the finished pieces alone. A detour counts with its full length.
5. The last stage has 46,448,640 positions and needs at most 26 moves.
6. The stages are linked, from the solved end upwards. For a stage S and a position x of its pieces, V(x) is a number of moves that is enough for **every** position of the puzzle that looks like x in stage S, with all earlier stages solved. To show V(x), the program finds several solutions of x. For each state y of the next stage, one of them has to leave a state y' such that its length plus the next V(y') is at most V(x).
7. The largest V of the first stage is the bound: **124**.

| Stage | Positions | Largest V from here to the end |
|---|---|---|
| 1 | 10,711,440 | 124 |
| 2 | 384,943,104 | 118 |
| 3 | 2,250 | 107 |
| 4 | 159,134,976 | 103 |
| 5 | 75,841,920 | 91 |
| 6 | 31,726,080 | 80 |
| 7 | 44,089,920 | 66 |
| 8 | 230,630,400 | 55 |
| 9 | 46,448,640 | 26 |

The solutions are found with random choices. That cannot make the result wrong: a solution that is not found only makes V larger.

## The second program

It is `search/ck/chk2.cpp`, with the log `logs/recheck.log`.

- `pts.py` builds the solid in space and shows that all 48 turns match the first program's model.
- `chk2.cpp` has its own numbering of the positions. It searches every stage again and finds the same sizes.
- It takes three things from the first program: the list of stages, the list of detours and the claimed values V. It trusts none of them. It checks that every detour keeps the earlier stages solved. It accepts a value only if a turn or detour leads to a value that is low enough, or if its own solutions show it.
- All values were shown, with none left over.

Also, 200 random positions were solved down the stages and replayed on the model in space. All ended solved and within their bound. The longest solution had 111 moves and the mean was 101.3 (`logs/sol124.txt`, `logs/random124.out`). This is a sample.

## About the logs

- `logs/last-two.log`: stages 9 and 8. `logs/links.log`: stages 7 to 4. `logs/links-top.log`: stages 3 to 1.
- The runs in `links-top.log` were not logged to a file. The text was copied afterwards from a saved record of the output. The first stage is there twice: the first run gave 125, a longer one 124.
- In `recheck.log` the first three stages are first checked as separate searches, then as links. The first stage was started several times before its full run.

`python3 check_logs.py` checks in a second that the logs cover all nine stages, that the sizes multiply to the number of positions, and that both programs give the same largest values. It does not repeat the search.

## Running it again

The first program needs a processor with AVX-512 VBMI. Both need about 15 GB of memory and 4 cores. The value tables are not saved here, because they are too large. The random choices differ from run to run, so a new run can end a little higher or lower.

In `search/`:

    for x in macgen bfsq vjoin relax down2 dumpgen dumpmv; do g++ -O3 -march=native -w $x.cpp -o $x -lpthread; done
    for x in chk2 conv; do g++ -O3 -march=native -w ck/$x.cpp -o ck/$x -lpthread; done
    mkdir -p V D4 mac
    python3 ck1.py && python3 ck/pts.py       # the model in space (needs numpy); writes ck/moves.txt

Then make the detour lists with the commands in `detour-lists.txt`. `tail4.sh` made stages 9 and 8, `drive.sh` stages 7 to 4 (with `WORK=1.2e11` for stage 7 and `WORK=6e10` above it), and the commands in `links-top.log` the rest. The scripts call `vjoin3`, which is `vjoin`.
`run2.sh` runs the second program. `gens/` holds the lists of turns and detours that it used, one file per stage; copy them into `ck/`. `top.sh` has the last command and the 200 random positions.

To replay the saved solutions: `python3 replay.py ../face-turns/logs/sol124.txt`.

The list of stages was chosen by measuring many possible stages. Those programs are not included, and the proof does not depend on how the list was chosen.
