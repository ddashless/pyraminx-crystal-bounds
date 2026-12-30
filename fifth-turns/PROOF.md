# Pyraminx Crystal: at most 161 fifth turns

A 72 degree turn of a face counts as 1, so a 144 degree turn counts as 2.

**Status.** Computer proof. All nine stages were searched in full, and all nine were confirmed by a second, separately written program. Nobody outside has reviewed it. It is not in Lean.

The stages and the argument are the same as for [face turns](../face-turns/PROOF.md). Only the cost of a turn differs, also inside the detours.

| Stage | Positions | Largest V from here to the end |
|---|---|---|
| 1 | 10,711,440 | 161 |
| 2 | 384,943,104 | 153 |
| 3 | 2,250 | 139 |
| 4 | 159,134,976 | 133 |
| 5 | 75,841,920 | 118 |
| 6 | 31,726,080 | 102 |
| 7 | 44,089,920 | 84 |
| 8 | 230,630,400 | 70 |
| 9 | 46,448,640 | 34 |

- **Stage 8:** 2,622,916 of its positions were not searched, because of a time limit. They got their depth plus 34 instead, which is a true bound for them. `relax.cpp` then lowered the largest values. The logs of stages 8 and 9 of the first program were not kept; the second program shows all their values.
- **Stage 1:** the first run gave 162 (`logs/links.log`). A longer one left 1,574 positions at 162 (`logs/top161.log`), and a third brought those to 161 (`logs/top161b.log`).
- **Second program:** `search/chk2.cpp` is the face turn checker with the cost of each turn taken from the moves themselves. Its log is `logs/recheck.log`. It confirms the 162 first and then the 161. All values were shown, with none left over.

`python3 check_logs.py` checks that the logs cover the stages, that the sizes multiply to the number of positions, and that both programs give the same largest values. It does not repeat the search.

## Running it again

Copy the top folder `search/` to a new folder, then copy the files of `fifth-turns/search/` over it, with `chk2.cpp` into `ck/`. Compile as described for face turns, and make the detour lists with the fifth turn commands in `detour-lists.txt`. `run5.sh` runs the first program. It reads a list of the last six stages, which you make first:

    sed 's/.* 3ad50000ff000/3ad50000ff000/' c1.txt > cT.txt

It stops before the first three stages. They were linked by hand, with `KF=5`, `KF=8` and `KF=8` set, in the order in which they are linked. `run5t.sh` and `run5u.sh` run the second program.
