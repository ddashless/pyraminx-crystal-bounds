import Crystal.Bound
import Crystal.Data
/-! Run 8: every position of the last stage is solved in at most 26 turns. -/
namespace Crystal
theorem run8 : full s8 26 = true := by native_decide
end Crystal
