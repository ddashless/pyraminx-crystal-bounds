# Pyraminx Crystal: upper bounds for God's number

The Pyraminx Crystal is a dodecahedron with 20 corners, 30 edges and no centre pieces. A turn moves 5 corners and 10 edges.

| Metric | Bound | Previously listed | Here | Proof | In Lean 4 |
|---|---|---|---|---|---|
| Face turns: any turn of a face counts as 1 | upper | none found | **122** | [face-turns/lean/README.md](face-turns/lean/README.md) | yes, with no search result assumed; Lean's compiler is trusted too |
| Face turns, by our C++ programs | upper | none found | **124** | [face-turns/PROOF.md](face-turns/PROOF.md) | this is a separate, weaker result |
| Fifth turns: each 72 degree turn counts as 1 | upper | none found | **161** | [fifth-turns/PROOF.md](fifth-turns/PROOF.md) | no |

"None found": the row in the [God's Algorithm table](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm) of the speedsolving.com wiki had no upper bound on 28 December 2026, and we found none elsewhere. There may be one that we missed. The table lists lower bounds of 41 face turns and 50 fifth turns, from [this thread](https://www.speedsolving.com/threads/dodecahedron-and-other-gods-numbers.87369/). We have no lower bound of our own.

**Status.** These are computer proofs. Nobody outside has reviewed them. The programs, the Lean files and this text were written with an AI system.

## How sure is each part?

| Result | Evidence |
|---|---|
| 122 face turns | Lean only. Lean runs all nine searches itself and checks that the programs are right. No second program has shown the 122 |
| 124 face turns | All nine stages searched in full, and every value shown again by a second, separately written program |
| 161 fifth turns | The same, with the turns counted differently |

## What is where

- `face-turns/`: the 124 with its logs, and `lean/` with the 122
- `fifth-turns/`: the 161 with its logs, and the programs that differ from the face turn ones
- `search/`: the programs for both metrics. `search/ck/` is the second program

## Credits

Names are the ones shown on the posts. None of these people took part in this work or has reviewed it.

- **Ben Whitmore**: the idea of solving in stages with fewer and fewer free pieces, proposed for the Megaminx in the thread [Development of a Megaminx solver](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/) (post 10, August 2024).
- Solving a puzzle in stages through smaller and smaller groups goes back to **Morwen Thistlethwaite** and **Herbert Kociemba**, on the 3x3.
- **Jaap Scherphuis**: the number of positions, on his [page about the puzzle](https://www.jaapsch.net/puzzles/pyracrys.htm). Our stage sizes multiply to the same number.

The stages, the way they are linked, the detours and all programs were made for this project. Someone may have used similar ideas before. No code or tables were copied.
