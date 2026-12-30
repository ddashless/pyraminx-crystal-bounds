import Crystal.Parity
/-! # The levels of a stage are right -/
namespace Crystal

/-- Everything we need to know about a stage. `x` and `y` are the first two numbers of a position; the twists of `qH` and `qL`
give the third one. -/
structure Model (F : List Nat) (S : Stage) where
  x : List Nat → Nat
  y : List Nat → Nat
  qH : List Nat
  tH : List Nat
  qL : List Nat
  tL : List Nat
  QH : List Nat → Prop
  QL : List Nat → Prop
  H : Law (State F) S.H (qH ++ tH) x QH
  L : Law (State F) S.L (qL ++ tL) y QL
  h0 : x [] = S.H.home
  l0 : y [] = S.L.home
  rH : S.rH = qH.map fold
  rL : S.rL = qL.map fold
  N : S.N = size (S.rH ++ S.rL)
  N60 : S.N ≤ 60
  lH : ∀ t ∈ qH ++ tH, t < 120
  lL : ∀ t ∈ qL ++ tL, t < 120
  pH : S.PH = (qH ++ tH).map (rd CN)
  pL : S.PL = (qL ++ tL).map (rd CN)
  par : ∀ k ∈ S.par, parOK F ((qH ++ tH) ++ (qL ++ tL)) k = true
  dH : ∀ g, State F g → distinct ((qH ++ tH).map fun t => rd CN (follow g t)) = true
  dL : ∀ g, State F g → distinct ((qL ++ tL).map fun t => rd CN (follow g t)) = true
  dHL : ∀ g, State F g → ∀ s ∈ qH ++ tH, ∀ t ∈ qL ++ tL, rd CN (follow g s) ≠ rd CN (follow g t)
  fit : rowsFit S = true

/-- Words that keep the finished points home. -/
structure Keeps (F : List Nat) (w : List Nat) : Prop where
  legal : Legal w
  fix : ∀ q, q ∈ F → follow w q = q
def keepsOK (F : List Nat) (w : List Nat) : Bool :=
  w.all (fun m => decide (m < 48)) && F.all (fun q => follow w q == q)
def gensOK (F : List Nat) (g : Array (List Nat)) : Bool := below g.size fun j => keepsOK F (g.getD j [])

section
variable {F : List Nat}
theorem Keeps.nil : Keeps F [] := ⟨Legal.nil, fun q _ => follow_nil q⟩
theorem Keeps.append {v w} (hv : Keeps F v) (hw : Keeps F w) : Keeps F (v ++ w) :=
  ⟨hv.legal.append hw.legal, fun q h => by rw [follow_append, hv.fix q h, hw.fix q h]⟩
theorem State.append {g w} (hg : State F g) (hw : Keeps F w) : State F (g ++ w) :=
  ⟨hg.legal.append hw.legal, fun q h => by rw [follow_append, hg.fix q h, hw.fix q h]⟩
theorem keeps_of {w} (h : keepsOK F w = true) : Keeps F w := by
  unfold keepsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩
theorem gens_keep {g} (h : gensOK F g = true) (j) : Keeps F (g.getD j []) := by
  by_cases c : j < g.size
  · exact keeps_of (below_iff.1 h j c)
  · rw [getD_ge (by omega)]; exact Keeps.nil

theorem persistent {α : Type} (a : α) : Runtime.markPersistent a = a := rfl
theorem rd_empty (i) : rd #[] i = 0 := rd_ge (Nat.zero_le _)
theorem getD_nil {α : Type} (i : Nat) (d : α) : (#[] : Array α).getD i d = d := getD_ge (show 0 ≤ i from Nat.zero_le _)
theorem seg_empty (h) : seg #[] h = #[] := getD_nil h _
theorem seg_tasks {n} {f : Nat → Array Nat} {h} (l : h < n) : seg (tasks n f) h = f h := getD_tasks l
theorem getD_nine {α : Type} (a b c d e f g h i : α) (j x) : (#[a, b, c, d, e, f, g, h, i] : Array α).getD (j + 9) x = x := getD_ge (show 9 ≤ j + 9 by omega)

variable {S : Stage} (M : Model F S)
/-- The third number of a position. -/
def Model.z (g : List Nat) : Nat := mix (S.rH ++ S.rL) ((M.qH ++ M.qL).map fun t => rd TW (follow g t))
theorem Model.rads : S.rH ++ S.rL = (M.qH ++ M.qL).map fold := by rw [M.rH, M.rL, List.map_append]
theorem Model.small : ∀ t ∈ M.qH ++ M.qL, t < 120 := fun t h => (List.mem_append.1 h).elim (fun h => M.lH t (List.mem_append.2 (.inl h))) fun h => M.lL t (List.mem_append.2 (.inl h))
theorem Model.z_lt {g} (h : State F g) : M.z g < S.N := by
  unfold z
  rw [M.N, M.rads]
  exact mix_lt (fits_map fun t ht => TW_lt h.legal (M.small t ht))
theorem Model.map {f g h} (hg : State F g) (hh : State F h) (e : ∀ q, q < 120 → f (follow g q) = follow h q) :
    S.cH f (M.x g) + S.cL f (M.y g) < 64 ∧ S.add (M.z g) (S.cH f (M.x g) + S.cL f (M.y g)) = M.z h := by
  let d := fun t => rd TW (f (ref (follow g t)))
  have k : ∀ t, t < 120 → d t < fold t ∧ rd TW (follow h t) = (rd TW (follow g t) + d t) % fold t := fun t ht => by
    obtain ⟨a, b, c⟩ := map_ref hg.legal hh.legal e ht
    have fh := follow_lt hh.legal ht
    refine ⟨?_, b⟩
    have := (TW_spec c).1
    rw [fold_cn c fh a, fold_type (follow_type hh.legal ht)] at this; exact this
  have eH : S.cH f (M.x g) = mix S.rH (M.qH.map d) := by
    unfold Stage.cH
    rw [M.H.list g hg, List.map_map, List.map_append, mix_extra]
    · rfl
    · rw [M.rH]; exact fits_map fun t ht => (k t (M.lH t (List.mem_append.2 (.inl ht)))).1
  have eL : S.cL f (M.y g) = size S.rH * mix S.rL (M.qL.map d) := by
    unfold Stage.cL
    rw [M.L.list g hg, List.map_map, List.map_append, mix_extra]
    · rfl
    · rw [M.rL]; exact fits_map fun t ht => (k t (M.lL t (List.mem_append.2 (.inl ht)))).1
  have s : S.cH f (M.x g) + S.cL f (M.y g) = mix (S.rH ++ S.rL) ((M.qH ++ M.qL).map d) := by
    rw [eH, eL, List.map_append, mix_append]
    rw [M.rH]; exact fits_map fun t ht => (k t (M.lH t (List.mem_append.2 (.inl ht)))).1
  rw [s]
  constructor
  · have a := mix_lt (fits_map (s := fold) (a := d) (l := M.qH ++ M.qL) fun t ht => (k t (M.small t ht)).1)
    rw [← M.rads, ← M.N] at a
    have := M.N60; omega
  · unfold Stage.add z
    rw [M.rads]
    exact add_mix fun t ht => ⟨TW_lt hg.legal (M.small t ht), (k t (M.small t ht)).1, (k t (M.small t ht)).2⟩
/-- The same by tables. -/
theorem Model.map_tab {f g h} (hg : State F g) (hh : State F h) (e : ∀ q, q < 120 → f (follow g q) = follow h q) {u v} (hu : u = S.H.act (S.H.prep f) (M.x g) * 64 + S.cH f (M.x g))
    (hv : v = S.L.act (S.L.prep f) (M.y g) * 64 + S.cL f (M.y g)) : u / 64 = M.x h ∧ v / 64 = M.y h ∧ S.add (M.z g) (u % 64 + v % 64) = M.z h := by
  obtain ⟨a, b⟩ := M.map hg hh e
  rw [M.H.act f g h hg hh e] at hu
  rw [M.L.act f g h hg hh e] at hv
  rw [hu, hv, mul_add_div' (by omega), mul_add_mod' (by omega), mul_add_div' (by omega), mul_add_mod' (by omega)]
  exact ⟨rfl, rfl, b⟩
theorem adders_sound {c w x i} (h : (pull ((adders S).getD c #[]) 10 0 w x).testBit i = true) : x.testBit i = true ∨ (i < S.N ∧ w.testBit (S.add i c) = true) := by
  by_cases l : c < S.N
  · unfold adders at h
    rw [getD_ofFn l] at h
    exact pull_sound' h
  · left
    rw [getD_ge (by unfold adders; rw [Array.size_ofFn]; omega)] at h
    have : ∀ r k w x, pull #[] r k w x = x := by
      intro r
      induction r with
      | zero => intro _ _ _; rfl
      | succ r ih =>
        intro k w x; unfold pull; split
        · rfl
        · rw [ih, rd_ge (show (#[] : Array Nat).size ≤ _ from Nat.zero_le _), Nat.or_zero]
    rw [this] at h; exact h

theorem clash_iff {a b : List Nat} : clash a b = true ↔ ∃ p, p ∈ a ∧ p ∈ b := by
  unfold clash; rw [List.any_eq_true]
  exact ⟨fun ⟨p, h, k⟩ => ⟨p, h, contains_iff.1 k⟩, fun ⟨p, h, k⟩ => ⟨p, h, contains_iff.2 k⟩⟩
/-- Which word of its row a position is in. -/
def Model.k (g : List Nat) : Nat := S.ci (M.x g) (M.y g)
theorem Model.row {g} (h : State F g) : S.nl (M.x g) ≤ S.L.N ∧ M.k g < S.nl (M.x g) ∧ S.ul (M.x g) (M.k g) = M.y g := by
  have f := M.fit
  unfold rowsFit at f
  dsimp only at f
  simp only [persistent] at f
  have f := below_iff.1 f _ (M.H.lt g h)
  rw [Bool.and_eq_true, decide_eq_true_eq] at f
  have q := below_iff.1 f.2 _ (M.L.lt g h)
  rw [getD_ofFn (M.L.lt g h)] at q
  dsimp only at q
  have no : clash (S.H.places (M.x g)) (S.L.places (M.y g)) = false := (Bool.not_eq_true _).mp fun c => by
    obtain ⟨p, a, b⟩ := clash_iff.1 c
    obtain ⟨s, s1, s2⟩ := M.H.places g h p a; obtain ⟨t, t1, t2⟩ := M.L.places g h p b
    exact M.dHL g h s s1 t t1 (s2.symm.trans t2)
  have e1 : distinct (S.H.places (M.x g)) = true := by rw [M.H.list g h]; exact M.dH g h
  have e2 : distinct (S.L.places (M.y g)) = true := by rw [M.L.list g h]; exact M.dL g h
  rw [e1, e2, no] at q
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
  exact ⟨f.1, q⟩
def Model.Home (g : List Nat) : Prop := M.x g = S.H.home ∧ M.y g = S.L.home ∧ M.z g = 0
def Model.Bit (B : Level) (g : List Nat) : Prop := (rd (seg B (M.x g)) (M.k g)).testBit (M.z g) = true
/-- `t` turns are enough to bring the pieces of the stage home. -/
def Model.Within (t : Nat) (g : List Nat) : Prop := ∃ v, Keeps F v ∧ v.length ≤ t ∧ M.Home (g ++ v)
def Model.LevelOK (t : Nat) (B : Level) : Prop := ∀ g, State F g → M.Bit B g → M.Within t g
theorem Model.Within.mono {M : Model F S} {t t' g} (h : M.Within t g) (l : t ≤ t') : M.Within t' g :=
  let ⟨v, a, b, c⟩ := h; ⟨v, a, Nat.le_trans b l, c⟩
theorem Model.not_empty {g} : ¬ M.Bit #[] g := by unfold Bit; rw [seg_empty, rd_empty, Nat.zero_testBit]; decide

theorem rd_mk {n v i : Nat} (h : i < n) : rd (mkArray n v) i = v := by
  unfold rd; simp only [Array.getD]; rw [dif_pos (by rw [Array.size_mkArray]; exact h)]; exact Array.getElem_mkArray _ _ _
theorem Model.free_ok {g} (h : State F g) : M.Bit (free S) g := by
  unfold Bit free seg
  dsimp only
  rw [getD_tasks (M.H.lt g h), rd_mk (M.row h).2.1, Nat.testBit_two_pow_sub_one, decide_eq_true (M.z_lt h)]
theorem Model.drop_ok {V k} (hk : k ∈ S.par) {g} (h : State F g) (hV : M.Bit V g) : M.Bit (dropOdd S V k) g := by
  obtain ⟨o, n, x, free⟩ := k
  unfold Bit at hV
  unfold Bit dropOdd
  dsimp only
  simp only [persistent]
  unfold seg at hV ⊢
  rw [getD_tasks (M.H.lt g h), rd_ofFn (M.row h).2.1]
  dsimp only
  simp only [(M.row h).2.2, getD_ofFn (M.L.lt g h)]
  split
  · next c => rw [c, Nat.zero_testBit] at hV; exact absurd hV (by decide)
  · rw [if_neg]
    · exact hV
    · have K := M.par _ hk
      have kk := K
      unfold parOK at kk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at kk
      have o50 : o + n ≤ 50 := by rcases kk.1.1.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      have tr : ∀ t, t < 120 → o ≤ rd CN t → rd CN (follow g t) - o = placeOf o g (rd CN t - o) := fun t ht l => by
        unfold placeOf
        rw [show o + (rd CN t - o) = rd CN t by omega]
        rw [show rd CN (follow g (rd RS (rd CN t))) = rd CN (follow g t) from follow_piece h.legal (piece ht).ref_lt ht (piece ht).ref_cn]
      rw [M.pH, M.pL, M.H.list g h, M.L.list g h]
      obtain ⟨a1, a2, a3⟩ := put_ok (o := o) (n := n) (f := placeOf o g) (φ := fun t => rd CN (follow g t)) (M.qH ++ M.tH) (Array.ofFn (n := n) fun i => i.val) (Array.size_ofFn _)
        fun t ht l => tr t (M.lH t ht) l
      obtain ⟨b1, b2, b3⟩ := put_ok (o := o) (n := n) (f := placeOf o g) (φ := fun t => rd CN (follow g t)) (M.qL ++ M.tL) _ a1 fun t ht l => tr t (M.lL t ht) l
      rw [Bool.not_eq_true]
      refine not_odd K h b1 fun i hi q => ?_
      rcases q with q | ⟨t, t1, t2⟩
      · refine b2 i (a2 i ?_)
        rw [rd_ofFn hi]
        unfold placeOf
        rw [h.fix _ q, (RS_spec (by omega)).2.1]; show i = _; omega
      · rcases List.mem_append.1 t1 with t1 | t1
        · exact b2 i (a3 i hi ⟨t, t1, t2⟩)
        · exact b3 i hi ⟨t, t1, t2⟩
theorem Model.valid {g} (h : State F g) : M.Bit (valid S) g := by
  unfold Crystal.valid
  have : ∀ (l : List (Nat × Nat × Nat × List Nat)) V, (∀ k ∈ l, k ∈ S.par) → M.Bit V g → M.Bit (l.foldl (dropOdd S) V) g := by
    intro l
    induction l with
    | nil => exact fun _ _ b => b
    | cons k l ih => exact fun V a b => ih _ (fun k hk => a k (List.mem_cons_of_mem _ hk)) (M.drop_ok (a k (List.mem_cons_self _ _)) h b)
  exact this _ _ (fun _ h => h) (M.free_ok h)

theorem Model.start : M.LevelOK 0 (start S) := by
  intro g h b
  refine ⟨[], Keeps.nil, Nat.le_refl _, ?_⟩
  rw [List.append_nil]
  unfold Bit Crystal.start seg at b
  rw [getD_ofFn (M.H.lt g h)] at b
  dsimp only at b
  split at b
  · next hx =>
    rw [rd_ofFn (M.row h).2.1] at b
    dsimp only at b
    split at b
    · next hk =>
      have hy : M.y g = S.L.home := by
        have r0 := (M.row (g := []) ⟨Legal.nil, fun q _ => follow_nil q⟩).2.2
        rw [← (M.row h).2.2, hk, hx, ← M.l0, ← M.h0]
        exact r0
      rw [show (1 : Nat) = 1 <<< 0 from rfl, testBit_one_shift, decide_eq_true_eq] at b
      exact ⟨hx, hy, b.symm⟩
    · rw [Nat.zero_testBit] at b; exact absurd b (by decide)
  · rw [rd_empty, Nat.zero_testBit] at b; exact absurd b (by decide)

/-! ## One more turn -/
def RowOK (P : Nat → Nat → Prop) (out : Array Nat) : Prop := ∀ a b, (rd out a).testBit b = true → P a b
theorem rowMove_ok {P : Nat → Nat → Prop} {B U C l td : Array Nat} {c} (h : ∀ a b, (rd B (rd C (rd l (rd U a) / 64))).testBit (S.add b (c + rd l (rd U a) % 64)) = true → b < S.N → P a b) :
    ∀ r i out, RowOK P out → RowOK P (rowMove (adders S) B U C l td c r i out)
  | 0, _, _, k => by unfold rowMove; exact k
  | r + 1, i, out, k => by
    unfold rowMove
    dsimp only
    split
    · exact rowMove_ok h r _ _ k
    · apply rowMove_ok h r
      intro a b c
      rw [rd_setD] at c
      split at c
      · next q =>
        rw [q.1] at c
        rcases adders_sound c with d | d
        · exact k a b d
        · exact h a b d.2 d.1
      · exact k a b c

theorem Model.move {g : Array (List Nat)} (hG : gensOK F g = true) {j} (hj : j < g.size) : ∃ m : Move, (moves S g).getD j default = m ∧ m.c = (g.getD j []).length ∧
    ∀ q, State F q → rd m.h (M.x q) / 64 = M.x (q ++ g.getD j []) ∧ rd m.l (M.y q) / 64 = M.y (q ++ g.getD j []) ∧ S.add (M.z q) (rd m.h (M.x q) % 64 + rd m.l (M.y q) % 64) = M.z (q ++ g.getD j []) := by
  refine ⟨_, rfl, ?_⟩
  unfold moves
  rw [getD_tasks hj]
  dsimp only
  have K := gens_keep hG j
  refine ⟨rfl, fun q hq => ?_⟩
  have hq' := hq.append K
  have e : ∀ p, p < 120 → rd (tabOf (follow (g.getD j []))) (follow q p) = follow (q ++ g.getD j []) p := fun p hp => by
    rw [tabOf_spec (follow_lt hq.legal hp), follow_append]
  exact M.map_tab hq hq' e (by unfold moveH; rw [rd_ofFn (M.H.lt q hq)]) (by unfold moveL; rw [rd_ofFn (M.L.lt q hq)])

/-- `Bs[c]` holds positions that need at most `t + 1 - c` turns. -/
def Model.Window (t : Nat) (Bs : Array Level) : Prop := ∀ c g, State F g → M.Bit (Bs.getD c #[]) g → ∃ s, s + c ≤ t + 1 ∧ M.Within s g

theorem Model.rowMoves {g : Array (List Nat)} (hG : gensOK F g = true) {t Bs} (W : M.Window t Bs) {h td} :
    ∀ r j out, RowOK (fun a b => ∀ q, State F q → M.x q = h → M.k q = a → M.z q = b → M.Within (t + 1) q) out →
      RowOK (fun a b => ∀ q, State F q → M.x q = h → M.k q = a → M.z q = b → M.Within (t + 1) q) (rowMoves S (adders S) Bs (moves S g) h td r j out)
  | 0, _, _, k => by unfold Crystal.rowMoves; exact k
  | r + 1, j, out, k => by
    unfold Crystal.rowMoves
    split
    · exact k
    · next c =>
      have hj : j < g.size := by
        have : (moves S g).size = g.size := size_tasks
        omega
      obtain ⟨m, m1, m2, m4⟩ := M.move hG hj
      dsimp only
      rw [m1]
      apply Model.rowMoves hG W
      split
      · exact k
      · apply rowMove_ok _ _ _ _ k
        intro a b hb _ q hq hx hy hz
        obtain ⟨e1, e2, e3⟩ := m4 q hq
        have hu : rd (S.U.getD h #[]) a = M.y q := by rw [← hx, ← hy]; exact (M.row hq).2.2
        rw [hu, ← hx, ← hz, e1, e2, e3] at hb
        obtain ⟨s, s1, v, v1, v2, v3⟩ := W _ _ (hq.append (gens_keep hG j)) hb
        refine ⟨g.getD j [] ++ v, (gens_keep hG j).append v1, by rw [List.length_append]; omega, ?_⟩
        rw [← List.append_assoc]; exact v3
theorem Model.rowBlocks {g : Array (List Nat)} (hG : gensOK F g = true) {t Bs} (W : M.Window t Bs) {h V NL} :
    ∀ r j out, RowOK (fun a b => ∀ q, State F q → M.x q = h → M.k q = a → M.z q = b → M.Within (t + 1) q) out →
      RowOK (fun a b => ∀ q, State F q → M.x q = h → M.k q = a → M.z q = b → M.Within (t + 1) q) (rowBlocks S (adders S) Bs (moves S g) V h NL r j out)
  | 0, _, _, k => by unfold Crystal.rowBlocks; exact k
  | r + 1, j, out, k => by
    unfold Crystal.rowBlocks
    dsimp only
    split
    · exact k
    · exact Model.rowBlocks hG W r _ _ (M.rowMoves hG W _ _ _ k)
theorem rd_zeros (n i) : rd (mkArray n 0) i = 0 := by
  by_cases h : i < n
  · unfold rd; simp only [Array.getD]; rw [dif_pos (by rw [Array.size_mkArray]; exact h)]; exact Array.getElem_mkArray _ _ _
  · exact rd_ge (by rw [Array.size_mkArray]; omega)
theorem Model.spread {g : Array (List Nat)} (hG : gensOK F g = true) {t Bs V old} (W : M.Window t Bs) (O : M.LevelOK t old) :
    M.LevelOK (t + 1) (spread S (adders S) V (moves S g) Bs old) := by
  intro q hq b
  unfold Bit Crystal.spread at b
  dsimp only at b
  rw [seg_tasks (M.H.lt q hq)] at b
  let R := fun a b => ∀ p, State F p → M.x p = M.x q → M.k p = a → M.z p = b → M.Within (t + 1) p
  have old' : RowOK R (seg old (M.x q)) := by
    intro a b h p hp hx hy hz
    rw [← hx, ← hy, ← hz] at h
    exact (O p hp h).mono (by omega)
  have first : RowOK R (if (seg old (M.x q)).size = 0 then mkArray (S.nl (M.x q)) 0 else seg old (M.x q)) := by
    split
    · intro a b h; rw [rd_zeros, Nat.zero_testBit] at h; exact absurd h (by decide)
    · exact old'
  have K : RowOK R _ := M.rowBlocks hG W (V := seg V (M.x q)) (NL := S.nl (M.x q)) (((moves S g).size + 63) / 64) 0 _ first
  generalize Crystal.rowBlocks S (adders S) Bs (moves S g) (seg V (M.x q)) (M.x q) (S.nl (M.x q)) (((moves S g).size + 63) / 64) 0
    (if (seg old (M.x q)).size = 0 then mkArray (S.nl (M.x q)) 0 else seg old (M.x q)) = out at b K
  split at b
  · exact K _ _ b q hq rfl rfl rfl
  · rw [rd_empty, Nat.zero_testBit] at b; exact absurd b (by decide)

theorem Model.fresh {t N old} (h : M.LevelOK (t + 1) N) (O : M.LevelOK t old) : M.LevelOK (t + 1) (fresh S N old) := by
  intro q hq b
  unfold Bit Crystal.fresh at b
  dsimp only at b
  rw [seg_tasks (M.H.lt q hq)] at b
  split at b
  · exact h q hq b
  · split at b
    · by_cases l : M.k q < (seg N (M.x q)).size
      · rw [rd_ofFn l, Nat.testBit_xor] at b
        dsimp only at b
        cases c : (rd (seg N (M.x q)) (M.k q)).testBit (M.z q) with
        | true => exact h q hq c
        | false =>
          rw [c] at b
          cases d : (rd (seg old (M.x q)) (M.k q)).testBit (M.z q) with
          | true => exact (O q hq d).mono (by omega)
          | false => rw [d] at b; exact absurd b (by decide)
      · rw [rd_ge (by rw [Array.size_ofFn]; omega), Nat.zero_testBit] at b; exact absurd b (by decide)
    · rw [rd_empty, Nat.zero_testBit] at b; exact absurd b (by decide)

theorem Model.levels {g : Array (List Nat)} (hG : gensOK F g = true) {V lo} : ∀ (n t : Nat) (Bs : Array Level) (old : Level) (L : Array Level), M.Window t Bs → M.LevelOK t old → L.size = t →
    (∀ i, M.LevelOK i (L.getD i #[])) → ∀ i, M.LevelOK i ((levels S (adders S) V (moves S g) lo n t Bs old L).getD i #[])
  | 0, t, Bs, old, L, W, O, hs, h, i => by
    unfold Crystal.levels
    rw [getD_push]
    split
    · next c => rw [c, hs]; exact O
    · exact h i
  | n + 1, t, Bs, old, L, W, O, hs, h, i => by
    unfold Crystal.levels
    dsimp only
    have N := M.spread hG (V := V) W O
    refine Model.levels hG n (t + 1) _ _ _ ?_ N (by rw [Array.size_push, hs]) ?_ i
    · have up : ∀ c q, State F q → M.Bit (Bs.getD (c + 1) #[]) q → ∃ s, s + (c + 1 + 1) ≤ t + 1 + 1 ∧ M.Within s q := fun c q hq b => by
        obtain ⟨s, s1, s2⟩ := W (c + 1) q hq b; exact ⟨s, by omega, s2⟩
      intro c q hq b
      match c with
      | 0 => exact absurd b M.not_empty
      | 1 => exact ⟨t + 1, by omega, M.fresh N O q hq b⟩
      | 2 => exact up 0 q hq b
      | 3 => exact up 1 q hq b
      | 4 => exact up 2 q hq b
      | 5 => exact up 3 q hq b
      | 6 => exact up 4 q hq b
      | 7 => exact up 5 q hq b
      | 8 => exact up 6 q hq b
      | c + 9 => exact absurd b (by rw [getD_nine]; exact M.not_empty)
    · intro j
      rw [getD_push]
      split
      · next c =>
        split
        · exact fun q _ b => absurd b M.not_empty
        · rw [c, hs]; exact O
      · exact h j
theorem Model.allLevels {g : Array (List Nat)} (hG : gensOK F g = true) {V lo n} (i) : M.LevelOK i ((allLevels S (adders S) V (moves S g) lo n).getD i #[]) := by
  apply M.levels hG n 0
  · intro c q hq b
    match c with
    | 0 => exact absurd b M.not_empty
    | 1 => exact ⟨0, by omega, M.start q hq b⟩
    | c + 2 => exact absurd b (by rw [show (#[#[], Crystal.start S] : Array Level).getD (c + 2) #[] = #[] from getD_ge (show 2 ≤ c + 2 by omega)]; exact M.not_empty)
  · exact M.start
  · rfl
  · intro j; rw [getD_nil]; exact fun q _ b => absurd b M.not_empty
end
end Crystal
