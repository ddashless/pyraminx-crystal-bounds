import Crystal.Bound
/-! # From turns with one corner held still back to the puzzle

With a corner held still, a turn of a layer that contains this corner is done as the opposite turn of everything else. So after
each turn the puzzle may be rotated as a whole. There are 60 rotations, one for each corner sticker that sticker 0 can go to. -/
namespace Crystal

def longer (l : List (List Nat)) : List (List Nat) := l.bind fun w => (List.range 12).map fun a => a :: w
def someWords : List (List Nat) := let a := longer [[]]; let b := longer a; [] :: (a ++ b ++ longer b)
/-- Rotation `j` brings sticker 0 to `j`. -/
def rots : Array (List Nat) := Array.ofFn (n := 60) fun j => (someWords.find? fun w => goWhole w 0 == j.val).getD []
def RT : Array Nat := Array.ofFn (n := 7200) fun i => goWhole (rots.getD (i.val / 120) []) (i.val % 120)
/-- The turns of the puzzle, numbered as before. -/
def TT : Array Nat := Array.ofFn (n := 5760) fun i => times (turn (i.val / 120 / 4)) (i.val / 120 % 4 + 1) (i.val % 120)
/-- In the puzzle rotated by `j`, held turn `m` is turn `real j m`, and then the puzzle is rotated by `after j m`. -/
def real (j m : Nat) : Nat := 4 * (rd RT (120 * j + 5 * (m / 4)) / 5) + m % 4
def after (j m : Nat) : Nat := ((List.range 60).find? fun i => rd RT (120 * i + rd TM (120 * m)) == rd TT (120 * real j m + rd RT (120 * j))).getD 0
def heldOf (j t : Nat) : Nat := ((List.range 48).find? fun m => real j m == t).getD 0
def back (j : Nat) : Nat := ((List.range 60).find? fun i => rd RT (120 * i + rd RT (120 * j)) == 0).getD 0

theorem rot_turn : (below 60 fun j => below 48 fun m => let t := real j m; let i := after j m
    decide (t < 48) && decide (i < 60) && below 120 fun q => rd TT (120 * t + rd RT (120 * j + q)) == rd RT (120 * i + rd TM (120 * m + q))) = true := by native_decide
theorem rot_held : (below 60 fun j => below 48 fun t => decide (heldOf j t < 48) && real j (heldOf j t) == t) = true := by native_decide
theorem rot_back : (below 60 fun j => decide (back j < 60) && ((rots.getD j []).all fun f => decide (f < 12)) && below 120 fun q => decide (rd RT (120 * j + q) < 120) && rd RT (120 * back j + rd RT (120 * j + q)) == q) = true := by native_decide
theorem rot_none : (below 120 fun q => rd RT q == q) = true := by native_decide

theorem RT_spec {j q} (hj : j < 60) (hq : q < 120) : rd RT (120 * j + q) = goWhole (rots.getD j []) q := by
  unfold RT
  rw [rd_ofFn (show 120 * j + q < 7200 by omega)]
  dsimp only
  rw [show (120 * j + q) / 120 = j by omega, show (120 * j + q) % 120 = q by omega]
theorem TT_spec {t q} (ht : t < 48) (hq : q < 120) : rd TT (120 * t + q) = times (turn (t / 4)) (t % 4 + 1) q := by
  unfold TT
  rw [rd_ofFn (show 120 * t + q < 5760 by omega)]
  dsimp only
  rw [show (120 * t + q) / 120 = t by omega, show (120 * t + q) % 120 = q by omega]
theorem rot_lt {j q} (hj : j < 60) (hq : q < 120) : rd RT (120 * j + q) < 120 := by
  have := below_iff.1 rot_back j hj
  simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq] at this
  exact (this.2 q hq).1
/-- One turn, seen both ways. -/
theorem one_turn {j m q} (hj : j < 60) (hm : m < 48) (hq : q < 120) : real j m < 48 ∧ after j m < 60 ∧
    times (turn (real j m / 4)) (real j m % 4 + 1) (rd RT (120 * j + q)) = rd RT (120 * after j m + rd TM (120 * m + q)) := by
  have := below_iff.1 (below_iff.1 rot_turn j hj) m hm
  simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, by rw [← TT_spec this.1.1 (rot_lt hj hq)]; exact this.2 q hq⟩

theorem go_nil (q) : go [] q = q := rfl
theorem go_cons (f k g q) : go ((f, k) :: g) q = go g (times (turn f) k q) := rfl
/-- Turns of the puzzle, written as held turns. -/
theorem to_held (g : List Turn) (h : Allowed g) (j : Nat) (hj : j < 60) : ∃ w i, Legal w ∧ i < 60 ∧ ∀ q, q < 120 → go g (rd RT (120 * j + q)) = rd RT (120 * i + follow w q) := by
  induction g generalizing j with
  | nil => exact ⟨[], j, Legal.nil, hj, fun q _ => by rw [follow_nil, go_nil]⟩
  | cons t g ih =>
    obtain ⟨f, k⟩ := t
    obtain ⟨h1, h2, h3⟩ := h _ (List.mem_cons_self _ _)
    dsimp only at h1 h2 h3
    have a := below_iff.1 (below_iff.1 rot_held j hj) (4 * f + (k - 1)) (by omega)
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at a
    have o := one_turn hj a.1 (show 0 < 120 by omega)
    obtain ⟨w, i, w1, w2, w3⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) _ o.2.1
    refine ⟨heldOf j (4 * f + (k - 1)) :: w, i, fun m hm => ?_, w2, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact a.1
      · exact w1 m hm
    · have t := (one_turn hj a.1 hq).2.2
      rw [a.2, show (4 * f + (k - 1)) / 4 = f by omega, show (4 * f + (k - 1)) % 4 + 1 = k by omega] at t
      rw [go_cons, t, w3 _ (turn_spec a.1 hq).1, follow_cons]
/-- Held turns, written as turns of the puzzle. -/
theorem from_held (w : List Nat) (h : Legal w) (j : Nat) (hj : j < 60) : ∃ s i, Allowed s ∧ s.length = w.length ∧ i < 60 ∧ ∀ q, q < 120 → go s (rd RT (120 * j + q)) = rd RT (120 * i + follow w q) := by
  induction w generalizing j with
  | nil => exact ⟨[], j, fun _ h => absurd h (List.not_mem_nil _), rfl, hj, fun q _ => by rw [follow_nil, go_nil]⟩
  | cons m w ih =>
    have o := one_turn hj h.head (show 0 < 120 by omega)
    obtain ⟨s, i, s1, s2, s3, s4⟩ := ih h.tail _ o.2.1
    refine ⟨(real j m / 4, real j m % 4 + 1) :: s, i, fun x hx => ?_, by rw [List.length_cons, List.length_cons, s2], s3, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨show real j m / 4 < 12 by omega, Nat.succ_le_succ (Nat.zero_le _), show real j m % 4 + 1 < 5 by omega⟩
      · exact s1 x hx
    · rw [go_cons, (one_turn hj h.head hq).2.2, s4 _ (turn_spec h.head hq).1, follow_cons]

theorem solvable {n} (c : Cap [] n) : SolvableWithin n := by
  intro g hg
  obtain ⟨w, i, w1, w2, w3⟩ := to_held g hg 0 (by omega)
  obtain ⟨v, v1, v2, v3⟩ := c w ⟨w1, fun q h => absurd h (List.not_mem_nil _)⟩
  obtain ⟨s, j, s1, s2, s3, s4⟩ := from_held v v1 i w2
  have b := below_iff.1 rot_back j s3
  simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at b
  refine ⟨s, s1, by omega, rots.getD (back j) [], fun f hf => ?_, fun q hq => ?_⟩
  · have b' := below_iff.1 rot_back _ b.1.1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at b'
    exact b'.1.2 f hf
  · have z := (beq_iff_eq _ _).1 (below_iff.1 rot_none q hq)
    have a := w3 q hq
    rw [Nat.mul_zero, Nat.zero_add, z] at a
    rw [a, s4 _ (follow_lt w1 hq), ← follow_append, v3 q hq, ← RT_spec b.1.1 (rot_lt s3 hq)]
    exact (b.2 q hq).2
/-- The corner that is held still. -/
def heldCorner : List Nat := [45, 54, 55]
theorem hold_still : (below 48 fun m => heldCorner.all fun q => rd TM (120 * m + q) == q) = true := by native_decide
theorem hold_fix {q} (hq : q ∈ heldCorner) : ∀ {g : List Nat}, Legal g → follow g q = q
  | [], _ => follow_nil q
  | m :: g, h => by
    have := (beq_iff_eq _ _).1 (List.all_eq_true.1 (below_iff.1 hold_still m h.head) q hq)
    rw [follow_cons, this]; exact hold_fix hq h.tail
theorem solvable_held {n} (c : Cap heldCorner n) : SolvableWithin n :=
  solvable fun g s => c g ⟨s.legal, fun _ hq => hold_fix hq s.legal⟩
end Crystal
