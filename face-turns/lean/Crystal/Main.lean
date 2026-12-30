import Crystal.Whole
import Crystal.Data
import Crystal.Runs.R0
import Crystal.Runs.R1
import Crystal.Runs.R2
import Crystal.Runs.R3
import Crystal.Runs.R4
import Crystal.Runs.R5
import Crystal.Runs.R6
import Crystal.Runs.R7
import Crystal.Runs.R8
/-! # The Pyraminx Crystal can be solved in at most 122 face turns

`State F g`: after the turns `g`, the points `F` are home. `Cap F n`: every such position can be solved in at most `n` turns.
Stage `i` starts with the points `s_i.F` home. Its cap follows from the caps of the two stages after it and run `i`. -/
namespace Crystal
theorem capEnd : Cap (List.range 120) 0 := end_cap (by native_decide)
theorem ok0 : specOK s0 = true := by native_decide
theorem ok1 : specOK s1 = true := by native_decide
theorem ok2 : specOK s2 = true := by native_decide
theorem ok3 : specOK s3 = true := by native_decide
theorem ok4 : specOK s4 = true := by native_decide
theorem ok5 : specOK s5 = true := by native_decide
theorem ok6 : specOK s6 = true := by native_decide
theorem ok7 : specOK s7 = true := by native_decide
theorem ok8 : specOK s8 = true := by native_decide
theorem next0 : nextOK s0 s1.F = true := by native_decide
theorem next1 : nextOK s1 s2.F = true := by native_decide
theorem next2 : nextOK s2 s3.F = true := by native_decide
theorem next3 : nextOK s3 s4.F = true := by native_decide
theorem next4 : nextOK s4 s5.F = true := by native_decide
theorem next5 : nextOK s5 s6.F = true := by native_decide
theorem next6 : nextOK s6 s7.F = true := by native_decide
theorem next7 : nextOK s7 s8.F = true := by native_decide
theorem next8 : nextOK s8 (List.range 120) = true := by native_decide
theorem cap8 : Cap s8.F 26 := full_ok ok8 next8 capEnd run8
theorem cap7 : Cap s7.F 53 := link_ok ok7 ok8 next7 next8 cap8 capEnd (by decide) run7
theorem cap6 : Cap s6.F 65 := link_ok ok6 ok7 next6 next7 cap7 cap8 (by decide) run6
theorem cap5 : Cap s5.F 77 := link_ok ok5 ok6 next5 next6 cap6 cap7 (by decide) run5
theorem cap4 : Cap s4.F 88 := link_ok ok4 ok5 next4 next5 cap5 cap6 (by decide) run4
theorem cap3 : Cap s3.F 100 := link_ok ok3 ok4 next3 next4 cap4 cap5 (by decide) run3
theorem cap2 : Cap s2.F 104 := link_ok ok2 ok3 next2 next3 cap3 cap4 (by decide) run2
theorem cap1 : Cap s1.F 115 := link_ok ok1 ok2 next1 next2 cap2 cap3 (by decide) run1
theorem cap0 : Cap s0.F 122 := link_ok ok0 ok1 next0 next1 cap1 cap2 (by decide) run0
/-- Every position that turns can reach can be solved in at most 122 face turns. -/
theorem pyraminx_crystal_upper_bound : SolvableWithin 122 := solvable_held (show Cap heldCorner 122 from cap0)
end Crystal
#print axioms Crystal.pyraminx_crystal_upper_bound
