import Crystal.Bits
/-! # Points under turns -/
namespace Crystal

theorem below_iff {n p} : below n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem upto_ind {α : Type} {f : Nat → α → α} (P : Nat → α → Prop) : ∀ {r i a}, P i a → (∀ j a, i ≤ j → j < i + r → P j a → P (j + 1) (f j a)) → P (i + r) (upto f r i a)
  | 0, _, _, h, _ => h
  | r + 1, i, a, h, s => by
    rw [show i + (r + 1) = i + 1 + r by omega]
    exact upto_ind P (s i a (Nat.le_refl _) (by omega) h) fun j a h1 h2 => s j a (by omega) (by omega)
theorem loop_ind {α : Type} {f : Nat → α → α} (P : Nat → α → Prop) : ∀ {n a}, P 0 a → (∀ j a, j < n → P j a → P (j + 1) (f j a)) → P n (loop f n a)
  | 0, _, h, _ => h
  | n + 1, a, h, s => s n _ (Nat.lt_succ_self _) (loop_ind P h fun j a hj => s j a (Nat.lt_succ_of_lt hj))

/-! ## Arrays -/
theorem rd_ofFn {n : Nat} {f : Fin n → Nat} {i} (h : i < n) : rd (Array.ofFn f) i = f ⟨i, h⟩ := by
  unfold rd; simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem getD_ofFn {α : Type} {n : Nat} {f : Fin n → α} {i d} (h : i < n) : (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem getD_ge {α : Type} {A : Array α} {i d} (h : A.size ≤ i) : A.getD i d = d := by
  simp only [Array.getD]; rw [dif_neg (Nat.not_lt.2 h)]
theorem size_tasks {α : Type} [Inhabited α] {n} {f : Nat → α} : (tasks n f).size = n := by
  unfold tasks; rw [Array.size_map, Array.size_ofFn]
theorem getD_tasks {α : Type} [Inhabited α] {n} {f : Nat → α} {i d} (h : i < n) : (tasks n f).getD i d = f i := by
  have s : i < (tasks n f).size := by rw [size_tasks]; exact h
  simp only [Array.getD]
  rw [dif_pos s]
  show (tasks n f)[i] = f i
  unfold tasks
  rw [Array.getElem_map, Array.getElem_ofFn]; rfl
theorem rd_setD (A : Array Nat) (i x j : Nat) : rd (A.setD i x) j = if i = j ∧ j < A.size then x else rd A j := by
  unfold Array.setD
  split
  · next h =>
    unfold rd
    simp only [Array.getD, Array.size_set]
    by_cases hj : j < A.size
    · rw [dif_pos hj, dif_pos hj]
      show (A.set ⟨i, h⟩ x)[j]'_ = _
      rw [Array.get_set A ⟨i, h⟩ j hj x]
      by_cases e : i = j
      · rw [if_pos e, if_pos ⟨e, hj⟩]
      · rw [if_neg e, if_neg fun c => e c.1]; rfl
    · rw [dif_neg hj, dif_neg hj, if_neg fun c => hj c.2]
  · next h => rw [if_neg]; rintro ⟨rfl, c⟩; exact h c
theorem getD_push {α : Type} (A : Array α) (x : α) (i d) : (A.push x).getD i d = if i = A.size then x else A.getD i d := by
  simp only [Array.getD, Array.size_push]
  by_cases h : i < A.size
  · rw [dif_pos (Nat.lt_succ_of_lt h), dif_pos h, if_neg (Nat.ne_of_lt h)]
    exact Array.get_push_lt A x i h
  · by_cases e : i = A.size
    · subst e
      rw [dif_pos (Nat.lt_succ_self _), if_pos rfl]
      exact Array.get_push_eq A x
    · rw [dif_neg (by omega), dif_neg h, if_neg e]

/-! ## Turns -/
def nx : Array Nat := Array.ofFn (n := 120) fun q => nextOf q.val
theorem turns_ok : (below 48 fun m => below 120 fun q =>
    let r := rd TM (120 * m + q)
    decide (r < 120) && r / 60 == q / 60 && rd TM (120 * m + rd nx q) == rd nx r && below 120 fun p => decide (rd TM (120 * m + p) ≠ r) || p == q) = true := by native_decide
theorem piece_ok : (below 120 fun q => decide (rd nx q < 120) && rd nx q / 60 == q / 60 && decide (rd CN q < 50) && decide (rd RS (rd CN q) < 120) && rd CN (rd RS (rd CN q)) == rd CN q &&
    rd RS (rd CN q) / 60 == q / 60 && rd CN (rd nx q) == rd CN q && rd nx (rd nx (rd nx q)) == (if q < 60 then q else rd nx q) &&
    below 120 fun p => decide (rd CN p ≠ rd CN q) || p == q || p == rd nx q || p == rd nx (rd nx q)) = true := by native_decide
theorem piece_num : (below 50 fun p => decide (rd RS p < 120) && rd CN (rd RS p) == p && rd TW (rd RS p) == 0 && rd RS p / 60 == (if p < 20 then 0 else 1)) = true := by native_decide
theorem twist_ok : (below 120 fun q => decide (rd TW q < fold q) && (rd TW q == 0) == (q == rd RS (rd CN q)) && below 120 fun q' => q' / 60 != q / 60 ||
    ((decide (rd RS (rd CN q) ≠ q) || rd TW q' == (rd TW q + rd TW q') % fold q) &&
    (decide (rd RS (rd CN q) ≠ rd nx q) || rd TW q' == (rd TW q + rd TW (rd nx q')) % fold q) &&
    (decide (rd RS (rd CN q) ≠ rd nx (rd nx q)) || rd TW q' == (rd TW q + rd TW (rd nx (rd nx q'))) % fold q))) = true := by native_decide

theorem turn_spec {m q} (hm : m < 48) (hq : q < 120) : rd TM (120 * m + q) < 120 ∧ rd TM (120 * m + q) / 60 = q / 60 ∧
    rd TM (120 * m + rd nx q) = rd nx (rd TM (120 * m + q)) ∧ ∀ p, p < 120 → rd TM (120 * m + p) = rd TM (120 * m + q) → p = q := by
  have := below_iff.1 (below_iff.1 turns_ok m hm) q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  exact ⟨a, b, c, fun p hp e => (d p hp).resolve_left fun n => n e⟩
/-- `ref q` is the reference sticker of the piece or place with sticker `q`. -/
def ref (q : Nat) : Nat := rd RS (rd CN q)
structure Piece (q : Nat) : Prop where
  lt : rd nx q < 120
  type : rd nx q / 60 = q / 60
  num : rd CN q < 50
  ref_lt : ref q < 120
  ref_cn : rd CN (ref q) = rd CN q
  ref_type : ref q / 60 = q / 60
  cn : rd CN (rd nx q) = rd CN q
  same : ∀ p, p < 120 → rd CN p = rd CN q → p = q ∨ p = rd nx q ∨ p = rd nx (rd nx q)
theorem piece {q} (hq : q < 120) : Piece q := by
  have := below_iff.1 piece_ok q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, _⟩, i⟩ := this
  exact ⟨a, b, c, d, e, f, g, fun p hp h => by
    rcases i p hp with ((x | x) | x) | x
    · exact absurd h x
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr x)⟩
theorem RS_spec {p} (hp : p < 50) : rd RS p < 120 ∧ rd CN (rd RS p) = p ∧ rd TW (rd RS p) = 0 ∧ rd RS p / 60 = if p < 20 then 0 else 1 := by
  have := below_iff.1 piece_num p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
theorem TW_spec {q} (hq : q < 120) : rd TW q < fold q ∧ (rd TW q = 0 → q = ref q) := by
  have := below_iff.1 twist_ok q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨this.1.1, fun h => ?_⟩
  have e := this.1.2
  rw [h] at e
  exact (beq_iff_eq _ _).1 ((beq_iff_eq _ _).1 e).symm

/-- Lists of turn numbers. -/
def Legal (w : List Nat) : Prop := ∀ m, m ∈ w → m < 48
theorem Legal.nil : Legal [] := fun _ h => absurd h (List.not_mem_nil _)
theorem Legal.append {u v} (hu : Legal u) (hv : Legal v) : Legal (u ++ v) := fun m h => (List.mem_append.1 h).elim (hu m) (hv m)
theorem Legal.head {m w} (h : Legal (m :: w)) : m < 48 := h m (List.mem_cons_self _ _)
theorem Legal.tail {m w} (h : Legal (m :: w)) : Legal w := fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem followIn_cons (T : Array Nat) (m w q) : followIn T (m :: w) q = followIn T w (rd T (120 * m + q)) := rfl
theorem follow_cons (m w q) : follow (m :: w) q = follow w (rd TM (120 * m + q)) := followIn_cons TM m w q
theorem follow_nil (q) : follow [] q = q := by unfold follow followIn; rfl
theorem follow_append (u v q) : follow (u ++ v) q = follow v (follow u q) := by
  induction u generalizing q with
  | nil => rw [follow_nil]; rfl
  | cons m u ih => rw [List.cons_append, follow_cons, follow_cons]; exact ih _
theorem follow_lt {w q} (hw : Legal w) (h : q < 120) : follow w q < 120 := by
  induction w generalizing q with
  | nil => rw [follow_nil]; exact h
  | cons m w ih => rw [follow_cons]; exact ih hw.tail (turn_spec hw.head h).1
theorem follow_type {w q} (hw : Legal w) (h : q < 120) : follow w q / 60 = q / 60 := by
  induction w generalizing q with
  | nil => rw [follow_nil]
  | cons m w ih => rw [follow_cons]; have t := turn_spec hw.head h; exact (ih hw.tail t.1).trans t.2.1
theorem follow_nx {w q} (hw : Legal w) (h : q < 120) : follow w (rd nx q) = rd nx (follow w q) := by
  induction w generalizing q with
  | nil => rw [follow_nil, follow_nil]
  | cons m w ih =>
    have t := turn_spec hw.head h
    rw [follow_cons, follow_cons, t.2.2.1]; exact ih hw.tail t.1
theorem follow_inj {w p q} (hw : Legal w) (a : p < 120) (b : q < 120) (h : follow w p = follow w q) : p = q := by
  induction w generalizing p q with
  | nil => rw [follow_nil, follow_nil] at h; exact h
  | cons m w ih => rw [follow_cons, follow_cons] at h; exact (turn_spec hw.head b).2.2.2 p a (ih hw.tail (turn_spec hw.head a).1 (turn_spec hw.head b).1 h)

theorem tabOf_spec {f q} (h : q < 120) : rd (tabOf f) q = f q := by unfold tabOf; rw [rd_ofFn h]
theorem invTab_spec {w} (hw : Legal w) {q} (hq : q < 120) : rd (invTab w) (follow w q) = q := by
  have := loop_ind (f := fun q A => A.setD (follow w q) q) (fun n (A : Array Nat) => A.size = 120 ∧ (n ≤ 120 → ∀ q, q < n → rd A (follow w q) = q)) (n := 120) (a := mkArray 120 0)
    ⟨Array.size_mkArray _ _, fun _ q h => absurd h (Nat.not_lt_zero _)⟩ (fun j A hj ⟨s, h⟩ => ⟨by rw [Array.size_setD]; exact s, fun hn q hq => by
      rw [rd_setD]
      split
      · next c => exact follow_inj hw hj (by omega) c.1
      · next c =>
        apply h (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | h
        · exact h
        · subst h; exact absurd ⟨rfl, by rw [s]; exact follow_lt hw hj⟩ c⟩)
  exact this.2 (Nat.le_refl _) q hq

/-- Pieces stay together. -/
theorem follow_piece {w p q} (hw : Legal w) (a : p < 120) (b : q < 120) (h : rd CN p = rd CN q) : rd CN (follow w p) = rd CN (follow w q) := by
  have B := piece b; have f := follow_lt hw b
  rcases B.same p a h with c | c | c
  · rw [c]
  · rw [c, follow_nx hw b]; exact (piece f).cn
  · rw [c, follow_nx hw B.lt, follow_nx hw b]; exact ((piece (piece f).lt).cn).trans (piece f).cn
/-- What a map does to a sticker is known from what it does to the reference sticker of its place. -/
theorem map_ref {f : Nat → Nat} {g h : List Nat} (hg : Legal g) (hh : Legal h) (e : ∀ q, q < 120 → f (follow g q) = follow h q) {t} (ht : t < 120) :
    rd CN (f (ref (follow g t))) = rd CN (follow h t) ∧ rd TW (follow h t) = (rd TW (follow g t) + rd TW (f (ref (follow g t)))) % fold t ∧
      f (ref (follow g t)) < 120 := by
  have fg := follow_lt hg ht; have fh := follow_lt hh ht
  have T := below_iff.1 (by have := below_iff.1 twist_ok _ fg; rw [Bool.and_eq_true] at this; exact this.2) _ fh
  have ty : follow h t / 60 = follow g t / 60 := (follow_type hh ht).trans (follow_type hg ht).symm
  have fo : fold (follow g t) = fold t := by
    have := follow_type hg ht
    unfold fold
    by_cases c : t < 60
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at T
  rw [fo] at T
  have T := T.resolve_left fun n => n ty
  have P := piece fg
  have n1 := piece ht; have n2 := piece n1.lt
  have k1 := piece fh; have k2 := piece k1.lt
  rcases P.same _ P.ref_lt P.ref_cn with c | c | c
  · rw [c, e t ht]
    exact ⟨rfl, T.1.1.resolve_left fun n => n c, fh⟩
  · rw [c, ← follow_nx hg ht, e _ n1.lt, follow_nx hh ht]
    exact ⟨k1.cn, T.1.2.resolve_left fun n => n c, k1.lt⟩
  · rw [c, ← follow_nx hg ht, ← follow_nx hg n1.lt, e _ n2.lt, follow_nx hh n1.lt, follow_nx hh ht]
    exact ⟨k2.cn.trans k1.cn, T.2.resolve_left fun n => n c, k2.lt⟩

theorem fold_type {p q} (h : p / 60 = q / 60) : fold p = fold q := by
  unfold fold
  by_cases c : q < 60
  · rw [if_pos c, if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega)]
theorem fold_cn {p q} (hp : p < 120) (hq : q < 120) (h : rd CN p = rd CN q) : fold p = fold q := by
  have a := (piece hp).ref_type; have b := (piece hq).ref_type
  have e : ref p = ref q := by show rd RS (rd CN p) = rd RS (rd CN q); rw [h]
  rw [e] at a; exact fold_type (a.symm.trans b)
theorem TW_lt {g t} (hg : Legal g) (ht : t < 120) : rd TW (follow g t) < fold t := by
  rw [← fold_type (follow_type hg ht)]; exact (TW_spec (follow_lt hg ht)).1

/-! ## Positions -/
/-- The finished points `F` are home. -/
structure State (F : List Nat) (g : List Nat) : Prop where
  legal : Legal g
  fix : ∀ q, q ∈ F → follow g q = q
end Crystal
