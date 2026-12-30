# Lean proof: every Pyraminx Crystal position can be solved in 122 face turns

One move turns the layer of one of the 12 faces by any amount. A position is solved when it differs from the solved puzzle only by a rotation of the whole puzzle.

    theorem Crystal.pyraminx_crystal_upper_bound : SolvableWithin 122

The theorem has no hypotheses: **no search result is assumed**. Lean runs all the searches itself.

A separate search in C++, with the same nine stages, gives 124. The 122 comes from Lean alone: no second program has shown it.

## What has to be trusted

The searches are too large for Lean's kernel, so this is **not** a kernel-only proof.
They are checked with `native_decide`: Lean compiles the program, runs it, and accepts the answer. Some small tables are checked the same way.

So the result relies on Lean's kernel and also on Lean's compiler, its runtime (with the GMP number library), and the C compiler that comes with Lean.
Lean reports this as the axiom `Lean.ofReduceBool`. The other axioms are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no axiom of our own.

That the search programs are right (if the program says yes, the bound holds) is proved in Lean: `link_ok` for a link, `full_ok` for the last stage.

A reader also has to check that `Crystal/Defs.lean` describes the real puzzle.

## How it works

One corner is held still. A turn of a layer that contains this corner is then done as the opposite turn of everything else, so 48 turns are left. `Whole.lean` proves that a bound for these turns is a bound for the real puzzle.

The puzzle is solved in nine stages. Each stage brings some more pieces home, and keeps the finished ones home. It uses turns that respect the finished pieces, and also longer sequences that leave them alone. Such a sequence counts with its full length.

A *cap* of a stage is a number of moves that is enough for every position in which all earlier stages are finished. The last stage has 46,448,640 positions, and Lean searches all of them: its cap is 26. The end position after it has cap 0.

The caps then follow backwards, one link at a time. Let the next two stages have caps `c` and `e`. A link tries to show that `T + e` is a cap for this stage:
1. Positions of this stage that need at most `d` moves are fine if `d + c` is at most `T + e`.
2. For each of the other positions, the program looks for several sequences that finish this stage. Each of them also moves the pieces of the next stage. The program stops when, whatever the position of the next stage is, one of the sequences leaves a position that finishes both stages within `T` moves in total.

The sequences are found with random choices, but Lean tests every one that it uses. A poor choice can only make a run fail.

The caps from the first stage to the last:

122, 115, 104, 100, 88, 77, 65, 53, 26.

## Credits

- The idea of solving the puzzle in stages with fewer and fewer free pieces is from the thread [Development of a Megaminx solver](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/), which does this for the Megaminx.

The stages, the linking of the stages and all programs are our own.

## Files

| File | Content |
|---|---|
| `Defs.lean` | the puzzle, and what "solvable within n moves" means |
| `Engine.lean` | the search program |
| `Data.lean` | the nine stages |
| `Bits`, `Perm`, `Points`, `Coords`, `Parity` | tables, numbering of positions, and what they mean |
| `Sound`, `Join`, `Bound` | the program is right |
| `Whole` | from turns with one corner held still back to the puzzle |
| `Runs/` | the nine runs |
| `Main.lean` | the final theorem |
| `lakefile.lean` | build settings; the runs are kept uncompiled there, because loading a compiled run would repeat its search |

## Is it the same puzzle as in our programs?

This was tested, not proved. All 48 turns agree with those of the C++ programs (`check/moves.txt`) on all 120 stickers, up to the names of the stickers. After `lake build Programs`:

    lake env lean check/turns.lean > turns.out
    python3 check/cmp.py turns.out check/moves.txt

It should print `48 48 True`.

## Build

Install [Lean](https://lean-lang.org) through `elan`, then build the runs one at a time, because they share the memory:

    bash build.sh

The nine runs took about 3 hours 20 minutes on 4 processors with 15 GB of memory, the longest (`R6`) 1 hour 47 minutes. No library is needed.
The version is fixed in `lean-toolchain` (4.10.0); newer versions have not been tried.
