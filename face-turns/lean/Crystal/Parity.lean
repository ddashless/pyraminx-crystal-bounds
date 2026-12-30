import Crystal.Coords
import Crystal.Perm
/-! # Turns make even rearrangements -/
namespace Crystal

/-- Exchange the values `s` and `s + 1`. -/
def sw (s v : Nat) : Nat := if v = s then s + 1 else if v = s + 1 then s else v

theorem inv_congr {n p q} (h : ∀ x, x < n → p x = q x) : inv n p = inv n q :=
  sum_congr fun i hi => sum_congr fun j hj => by rw [h i hi, h j (Nat.lt_trans hj hi)]

theorem sw_lt {s n v} (hs : s + 1 < n) (h : v < n) : sw s v < n := by unfold sw; split <;> (try split) <;> omega
theorem sw_inj {s v w} (h : sw s v = sw s w) : v = w := by unfold sw at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
theorem IsPerm.sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : IsPerm n fun x => sw s (p x) :=
  ⟨fun x hx => sw_lt hs (h.lt x hx), fun x y hx hy e => h.inj x y hx hy (sw_inj e)⟩

theorem inv_sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : (inv n (fun x => sw s (p x)) + inv n p) % 2 = 1 := by
  obtain ⟨a, a1, a2⟩ := h.surj (show s < n by omega)
  obtain ⟨b, b1, b2⟩ := h.surj hs
  have ab : a ≠ b := fun e => by subst e; omega
  -- the two places, in order
  obtain ⟨lo, hi, l1, l2, l3⟩ : ∃ lo hi, lo < hi ∧ hi < n ∧ ((p lo = s ∧ p hi = s + 1) ∨ (p lo = s + 1 ∧ p hi = s)) := by
    by_cases c : a < b
    · exact ⟨a, b, c, b1, .inl ⟨a2, b2⟩⟩
    · exact ⟨b, a, by omega, a1, .inr ⟨b2, a2⟩⟩
  have term : ∀ i j, i < n → j < i → ¬ (i = hi ∧ j = lo) → (if sw s (p i) < sw s (p j) then 1 else 0) = (if p i < p j then 1 else 0) := by
    intro i j hi' hj c
    have ne : p i ≠ p j := fun e => by have := h.inj i j hi' (by omega) e; omega
    have q1 : p i = p hi → i = hi := h.inj i hi hi' l2
    have q2 : p i = p lo → i = lo := h.inj i lo hi' (by omega)
    have q3 : p j = p hi → j = hi := h.inj j hi (by omega) l2
    have q4 : p j = p lo → j = lo := h.inj j lo (by omega) (by omega)
    have nn : ¬ (p i = s ∧ p j = s + 1) ∧ ¬ (p i = s + 1 ∧ p j = s) := by
      constructor
      all_goals
        rintro ⟨x, y⟩
        rcases l3 with ⟨u, v⟩ | ⟨u, v⟩
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
    congr 1
    unfold sw
    apply propext
    split <;> split <;> (try split) <;> (try split) <;> omega
  have row := sum_change (f := fun j => if sw s (p hi) < sw s (p j) then 1 else 0) (g := fun j => if p hi < p j then 1 else 0) (x0 := lo) (n := hi) l1
    (fun j hj c => term hi j l2 hj (by omega))
  have all := sum_change (f := fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0) (g := fun i => sum i fun j => if p i < p j then 1 else 0)
    (x0 := hi) (n := n) l2 (fun i hi' c => sum_congr fun j hj => term i j hi' hj (by omega))
  have one : (if sw s (p hi) < sw s (p lo) then 1 else 0) + (if p hi < p lo then 1 else 0) = 1 := by
    have e1 : sw s s = s + 1 := if_pos rfl
    have e2 : sw s (s + 1) = s := by unfold sw; rw [if_neg (by omega), if_pos rfl]
    rcases l3 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v, e1, e2]
    · rw [if_pos (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
  dsimp only at row all
  have i1 : inv n (fun x => sw s (p x)) = sum n fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0 := rfl
  have i2 : inv n p = sum n fun i => sum i fun j => if p i < p j then 1 else 0 := rfl
  rw [i1, i2]
  omega

def sws (L : List Nat) (v : Nat) : Nat := L.foldl (fun v s => sw s v) v
theorem inv_sws {n} : ∀ {L : List Nat} {p}, (∀ s ∈ L, s + 1 < n) → IsPerm n p → (inv n (fun x => sws L (p x)) + inv n p + L.length) % 2 = 0
  | [], p, _, _ => by show (inv n p + inv n p + 0) % 2 = 0; omega
  | s :: L, p, h, hp => by
    have hs := h s (List.mem_cons_self _ _)
    have a := inv_sws (L := L) (fun t ht => h t (List.mem_cons_of_mem _ ht)) (hp.sw hs)
    have b := inv_sw hp hs
    show (inv n (fun x => sws L (sw s (p x))) + inv n p + (L.length + 1)) % 2 = 0
    omega

/-- Exchanges of neighbouring values that add up to `h`. -/
def swapsOf (n : Nat) (h : Nat → Nat) : List Nat :=
  let q := loop (fun v (A : Array Nat) => A.setD (h v) v) n (mkArray n 0)
  (loop (fun _ X => loop (fun s (X : Array Nat × List Nat) =>
    let a := rd X.1 s; let b := rd X.1 (s + 1)
    if a > b then ((X.1.setD s b).setD (s + 1) a, s :: X.2) else X) (n - 1) X) n (q, [])).2

/-- `R` names a point for each of `n` pieces, and `I` finds the place of a point. -/
def evenOK (n t : Nat) (R I : Nat → Nat) : Bool :=
  below 48 fun m =>
    let L := swapsOf n fun v => I (rd TM (120 * m + R v))
    L.all (fun s => decide (s + 1 < n)) && L.length % 2 == 0 && below 120 fun q => q / 60 != t || I (rd TM (120 * m + q)) == sws L (I q)
theorem inv_self (n) : inv n (fun x => x) = 0 := by
  have a : ∀ k t, t ≤ k → sum t (fun j => if k < j then 1 else 0) = 0 := by
    intro k t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro h; show _ + (if k < t then 1 else 0) = 0; rw [ih (by omega), if_neg (by omega)]
  show sum n (fun i => sum i fun j => if i < j then 1 else 0) = 0
  induction n with
  | zero => rfl
  | succ n ih => show _ + sum n _ = 0; rw [ih, a n n (Nat.le_refl _)]
theorem even_word {n t R I} (ok : evenOK n t R I = true) (hR : ∀ x, x < n → R x < 120 ∧ R x / 60 = t ∧ I (R x) = x)
    (P : ∀ g, Legal g → IsPerm n fun x => I (follow g (R x))) {g} (hg : Legal g) : inv n (fun x => I (follow g (R x))) % 2 = 0 := by
  have key : ∀ (u g : List Nat), Legal g → Legal u → (inv n (fun x => I (follow (g ++ u) (R x))) + inv n (fun x => I (follow g (R x)))) % 2 = 0 := by
    intro u
    induction u with
    | nil => intro g _ _; rw [List.append_nil]; omega
    | cons m u ih =>
      intro g hg hu
      have a := ih (g ++ [m]) (hg.append fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at a
      have t := below_iff.1 ok m hu.head
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff, Bool.or_eq_true, bne_iff_ne] at t
      have b := inv_sws t.1.1 (P g hg)
      have c : inv n (fun x => I (follow (g ++ [m]) (R x))) = inv n (fun x => sws (swapsOf n fun v => I (rd TM (120 * m + R v))) (I (follow g (R x)))) :=
        inv_congr fun x hx => by
          rw [follow_append, follow_cons, follow_nil]
          have r := hR x hx
          exact (t.2 _ (follow_lt hg r.1)).resolve_left (fun q => q ((follow_type hg r.1).trans r.2.1))
      omega
  have := key g [] Legal.nil hg
  have z : inv n (fun x => I (follow [] (R x))) = 0 := by
    rw [inv_congr (q := fun x => x) (fun x hx => by rw [follow_nil]; exact (hR x hx).2.2), inv_self]
  rw [z, List.nil_append] at this
  omega


/-! ## Counting only the pieces that are not home before -/
theorem sum_zero : ∀ n, sum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => sum_zero n
theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun x => f x + g x) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum]; rw [sum_add f g n]; omega
theorem sum_swap (f : Nat → Nat → Nat) (m) : ∀ n, sum n (fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j
  | 0 => (sum_zero m).symm
  | n + 1 => by
    show sum n (fun i => sum m fun j => f i j) + sum m (fun j => f n j) = sum m fun j => sum n (fun i => f i j) + f n j
    rw [sum_swap f m n, sum_add]
theorem sum_cut (f : Nat → Nat) {i} : ∀ {n}, i ≤ n → sum n (fun j => if j < i then f j else 0) = sum i f
  | 0, h => by rw [Nat.le_zero.1 h]; rfl
  | n + 1, h => by
    by_cases c : i = n + 1
    · subst c; exact sum_congr fun x hx => if_pos hx
    · show sum n _ + (if n < i then f n else 0) = _
      rw [if_neg (by omega), sum_cut f (by omega)]; rfl
theorem sum_rest (g : Nat → Nat) {i n} (h : i < n) : sum n (fun j => if i < j then g j else 0) + sum (i + 1) g = sum n g := by
  rw [← sum_cut g (show i + 1 ≤ n from h), ← sum_add]
  apply sum_congr; intro x _
  by_cases c : i < x
  · rw [if_pos c, if_neg (by omega)]; rfl
  · rw [if_neg c, if_pos (by omega)]; omega

abbrev ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0
/-- Pieces that stay do not change whether a rearrangement is even. -/
theorem inv_free {n p} (c : Nat → Bool) (P : IsPerm n p) (h : ∀ x, x < n → c x = false → p x = x) :
    (inv n p + sum n fun i => if c i = true then sum n (fun j => if i < j then ind (c j = true ∧ p j < p i) else 0) else 0) % 2 = 0 := by
  let T := fun f => sum n fun j => ind (j < f ∧ f < p j)
  let U := fun f => sum n fun i => ind (f < i ∧ p i < f)
  have TU : ∀ f, f < n → c f = false → T f = U f := fun f hf cf => by
    have e : sum n (fun x => ind (p x < f)) = sum n fun x => ind (x < f) := sum_perm (fun y => ind (y < f)) P
    have a : sum n (fun x => ind (x < f ∧ f < p x) + ind (p x < f)) = sum n fun x => ind (f < x ∧ p x < f) + ind (x < f) := sum_congr fun x hx => by
      have k : p x = f → x = f := fun q => P.inj x f hx hf (q.trans (h f hf cf).symm)
      have k2 : x = f → p x = f := fun q => by rw [q]; exact h f hf cf
      unfold ind
      split <;> split <;> split <;> split <;> omega
    rw [sum_add, sum_add, e] at a
    show sum n _ = sum n _; omega
  have i1 : inv n p = sum n fun i => sum n fun j => ind (j < i ∧ p i < p j) := sum_congr fun i hi => by
    rw [← sum_cut _ (Nat.le_of_lt hi)]
    exact sum_congr fun j _ => by unfold ind; by_cases q : j < i <;> simp [q]
  have i2 : (sum n fun i => if c i = true then sum n (fun j => if i < j then ind (c j = true ∧ p j < p i) else 0) else 0) =
      sum n fun i => sum n fun j => ind (c i = true ∧ c j = true ∧ j < i ∧ p i < p j) := by
    rw [sum_swap]
    exact sum_congr fun i _ => by
      split
      · next q => exact sum_congr fun j _ => by unfold ind; by_cases r : i < j <;> simp [q, r]
      · next q =>
        rw [← sum_zero n]
        exact sum_congr fun j _ => by unfold ind; simp [q]
  have pt : inv n p = (sum n fun i => sum n fun j => ind (c i = true ∧ c j = true ∧ j < i ∧ p i < p j)) + sum n (fun f => if c f = true then 0 else T f + U f) := by
    have s1 : sum n (fun f => if c f = true then 0 else T f + U f) = sum n fun i => sum n fun j => (if c i = true then 0 else ind (j < i ∧ i < p j)) + (if c j = true then 0 else ind (j < i ∧ p i < j)) := by
      have a : sum n (fun f => if c f = true then 0 else T f + U f) = sum n (fun i => sum n fun j => if c i = true then 0 else ind (j < i ∧ i < p j)) + sum n (fun j => sum n fun i => if c j = true then 0 else ind (j < i ∧ p i < j)) := by
        rw [← sum_add]
        exact sum_congr fun f _ => by
          split
          · rw [sum_zero]
          · rfl
      rw [a, sum_swap (fun j i => if c j = true then 0 else ind (j < i ∧ p i < j)), ← sum_add]
      exact sum_congr fun i _ => (sum_add _ _ n).symm
    rw [s1, i1, ← sum_add]
    refine sum_congr fun i hi => ?_
    rw [← sum_add]
    refine sum_congr fun j hj => ?_
    have a := h i hi; have b := h j hj
    unfold ind
    cases ci : c i <;> cases cj : c j <;> simp only [ci, cj, true_and, false_and, if_true, if_false, true_implies, false_implies] at a b ⊢
    · rw [a, b]; (repeat' split) <;> omega
    · rw [a]; (repeat' split) <;> omega
    · rw [b]; (repeat' split) <;> omega
    · rfl
  have ev : ∀ m, m ≤ n → sum m (fun f => if c f = true then 0 else T f + U f) % 2 = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have := ih (by omega)
      show (sum m _ + (if c m = true then 0 else T m + U m)) % 2 = 0
      split
      · omega
      · next q => rw [TU m (by omega) ((Bool.not_eq_true _).mp q)]; omega
  have := ev n (Nat.le_refl _)
  rw [i2]; omega

theorem smaller_sum (A : Array Nat) (v : Nat) (c : Nat → Bool) : ∀ r a k, smaller A v ((span r a).filter c) k + sum a (fun j => ind (c j = true ∧ rd A j < v)) = k + sum (a + r) (fun j => ind (c j = true ∧ rd A j < v))
  | 0, _, _ => rfl
  | r + 1, a, k => by
    have ih := fun k => smaller_sum A v c r (a + 1) k
    have e : sum (a + 1) (fun j => ind (c j = true ∧ rd A j < v)) = sum a (fun j => ind (c j = true ∧ rd A j < v)) + ind (c a = true ∧ rd A a < v) := rfl
    rw [e, show a + 1 + r = a + (r + 1) by omega] at ih
    unfold span
    cases ca : c a with
    | false =>
      rw [show (a :: span r (a + 1)).filter c = (span r (a + 1)).filter c by simp [List.filter, ca]]
      have := ih k
      rw [ca] at this
      have z : ind (false = true ∧ rd A a < v) = 0 := if_neg (by simp)
      omega
    | true =>
      rw [show (a :: span r (a + 1)).filter c = a :: (span r (a + 1)).filter c by simp [List.filter, ca]]
      unfold smaller
      by_cases q : rd A a < v
      · have := ih (k + 1)
        rw [if_pos q]
        have z : ind (c a = true ∧ rd A a < v) = 1 := if_pos ⟨ca, q⟩
        omega
      · have := ih k
        rw [if_neg q]
        have z : ind (c a = true ∧ rd A a < v) = 0 := if_neg fun w => q w.2
        omega
theorem invOn_sum (A : Array Nat) (c : Nat → Bool) (n) : ∀ r a k, a + r = n → invOn A ((span r a).filter c) k +
      sum a (fun i => if c i = true then sum n (fun j => if i < j then ind (c j = true ∧ rd A j < rd A i) else 0) else 0) =
    k + sum n (fun i => if c i = true then sum n (fun j => if i < j then ind (c j = true ∧ rd A j < rd A i) else 0) else 0)
  | 0, a, _, h => by rw [← h]; rfl
  | r + 1, a, k, h => by
    have ih := fun k => invOn_sum A c n r (a + 1) k (by omega)
    have e : ∀ f : Nat → Nat, sum (a + 1) f = sum a f + f a := fun _ => rfl
    simp only [e] at ih
    unfold span
    cases ca : c a with
    | false =>
      rw [show (a :: span r (a + 1)).filter c = (span r (a + 1)).filter c by simp [List.filter, ca]]
      have := ih k
      rw [ca, if_neg (by decide)] at this
      exact this
    | true =>
      rw [show (a :: span r (a + 1)).filter c = a :: (span r (a + 1)).filter c by simp [List.filter, ca]]
      unfold invOn
      have := ih (smaller A (rd A a) ((span r (a + 1)).filter c) k)
      rw [if_pos ca] at this
      have s := smaller_sum A (rd A a) c r (a + 1) k
      have t := sum_rest (fun j => ind (c j = true ∧ rd A j < rd A a)) (show a < n by omega)
      rw [show a + 1 + r = n by omega] at s
      dsimp only at t
      omega
theorem total_sum (A : Array Nat) : ∀ n, total A n = sum n (rd A)
  | 0 => rfl
  | n + 1 => by show total A n + _ = _ + _; rw [total_sum A n]

/-- Writing down places. `f` is the true rearrangement. -/
theorem put_ok {o n : Nat} {f : Nat → Nat} {φ : Nat → Nat} : ∀ (l : List Nat) (A : Array Nat), A.size = n → (∀ t ∈ l, o ≤ rd CN t → φ t - o = f (rd CN t - o)) →
    (put o (l.map (rd CN)) (l.map φ) A).size = n ∧ (∀ i, rd A i = f i → rd (put o (l.map (rd CN)) (l.map φ) A) i = f i) ∧
    ∀ i, i < n → (∃ t ∈ l, rd CN t = o + i) → rd (put o (l.map (rd CN)) (l.map φ) A) i = f i
  | [], A, h, _ => ⟨h, fun _ e => e, fun i _ ⟨t, h, _⟩ => absurd h (List.not_mem_nil _)⟩
  | t :: l, A, h, k => by
    let A' := if o ≤ rd CN t then A.setD (rd CN t - o) (φ t - o) else A
    have s : A'.size = n := by show (if _ then _ else _ : Array Nat).size = n; split; rw [Array.size_setD]; exact h; exact h
    have g : ∀ i, rd A i = f i → rd A' i = f i := fun i e => by
      show rd (if _ then _ else _ : Array Nat) i = _
      split
      · next c =>
        rw [rd_setD]; split
        · next q => rw [k t (List.mem_cons_self _ _) c, q.1]
        · exact e
      · exact e
    obtain ⟨a1, a2, a3⟩ := put_ok (f := f) (φ := φ) l A' s fun t ht => k t (List.mem_cons_of_mem _ ht)
    refine ⟨a1, fun i e => a2 i (g i e), fun i hi ⟨u, hu, e⟩ => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · refine a2 i ?_
      show rd (if _ then _ else _ : Array Nat) i = _
      rw [if_pos (by omega), rd_setD, if_pos ⟨by omega, by omega⟩, k u (List.mem_cons_self _ _) (by omega), show rd CN u - o = i by omega]
    · exact a3 i hi ⟨u, hu, e⟩

/-- The place of piece `o + i`. -/
def placeOf (o : Nat) (g : List Nat) (i : Nat) : Nat := rd CN (follow g (rd RS (o + i))) - o
def kindOK (t o n : Nat) : Bool := decide (o + n ≤ 50) && decide (sum n (fun x => x) = n * (n - 1) / 2) && evenOK n t (fun x => rd RS (o + x)) (fun q => rd CN q - o) &&
  (below n fun x => rd RS (o + x) / 60 == t) && below 120 fun q => q / 60 != t || (decide (o ≤ rd CN q) && decide (rd CN q < o + n))
theorem kinds : (kindOK 0 0 20 && kindOK 1 20 30) = true := by native_decide
theorem place_perm {t o n} (h : kindOK t o n = true) {g} (hg : Legal g) : IsPerm n (placeOf o g) ∧ inv n (placeOf o g) % 2 = 0 := by
  unfold kindOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, below_iff, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, _⟩, h2⟩, h3⟩, h4⟩ := h
  have r : ∀ x, x < n → rd RS (o + x) < 120 ∧ rd CN (rd RS (o + x)) = o + x := fun x hx => ⟨(RS_spec (by omega)).1, (RS_spec (by omega)).2.1⟩
  have b : ∀ g, Legal g → ∀ x, x < n → o ≤ rd CN (follow g (rd RS (o + x))) ∧ rd CN (follow g (rd RS (o + x))) < o + n := fun g hg x hx =>
    (h4 _ (follow_lt hg (r x hx).1)).resolve_left fun q => q ((follow_type hg (r x hx).1).trans (h3 x hx))
  have P : ∀ g, Legal g → IsPerm n (placeOf o g) := fun g hg => ⟨fun x hx => by have := b g hg x hx; unfold placeOf; omega, fun x y hx hy e => by
    have a := b g hg x hx; have c := b g hg y hy
    unfold placeOf at e
    have := piece_follow hg (r x hx).1 (r y hy).1 (by omega)
    rw [(r x hx).2, (r y hy).2] at this; omega⟩
  exact ⟨P g hg, even_word (R := fun x => rd RS (o + x)) (I := fun q => rd CN q - o) h2 (fun x hx => ⟨(r x hx).1, h3 x hx, by dsimp only; rw [(r x hx).2]; omega⟩) P hg⟩

/-- What `dropOdd` needs. `pts` are the placed pieces. -/
def parOK (F pts : List Nat) (k : Nat × Nat × Nat × List Nat) : Bool :=
  let (o, n, x, free) := k
  ((o == 0 && n == 20) || (o == 20 && n == 30)) && decide (x < n) && free == (span n 0).filter (fun i => !F.contains (rd RS (o + i))) &&
  below n fun i => i == x || F.contains (rd RS (o + i)) || pts.any fun q => rd CN q == o + i
theorem not_odd {F pts : List Nat} {o n x : Nat} {free : List Nat} (h : parOK F pts (o, n, x, free) = true) {g} (hg : State F g) {A : Array Nat}
    (hA : A.size = n) (h1 : ∀ i, i < n → (rd RS (o + i) ∈ F ∨ ∃ t ∈ pts, rd CN t = o + i) → rd A i = placeOf o g i) : oddRow n x free A = false := by
  unfold parOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff, contains_iff, List.any_eq_true] at h
  obtain ⟨⟨⟨k, hx⟩, hf⟩, all⟩ := h
  have K : ∃ t, kindOK t o n = true := by
    have := kinds
    rw [Bool.and_eq_true] at this
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, this.1⟩
    · exact ⟨1, this.2⟩
  obtain ⟨t, K⟩ := K
  obtain ⟨P, even⟩ := place_perm K hg.legal
  unfold kindOK at K
  simp only [Bool.and_eq_true, decide_eq_true_eq] at K
  obtain ⟨⟨⟨⟨K1, K2⟩, _⟩, _⟩, _⟩ := K
  have rest : ∀ i, i < n → i ≠ x → rd A i = placeOf o g i := fun i hi ne => h1 i hi (by
    rcases all i hi with (a | a) | a
    · exact absurd a ne
    · exact .inl a
    · exact .inr a)
  -- the missing one is at the place that is left
  have miss : n * (n - 1) / 2 - (total A n - rd A x) = placeOf o g x := by
    have a := sum_change (f := rd A) (g := placeOf o g) (x0 := x) (n := n) hx rest
    have b : sum n (placeOf o g) = sum n fun x => x := sum_perm (fun x => x) P
    have c := sum_change (f := rd A) (g := fun i => if i = x then 0 else rd A i) (x0 := x) (n := n) hx (fun i _ ne => (if_neg ne).symm)
    dsimp only at c
    rw [if_pos rfl] at c
    rw [total_sum]; omega
  unfold oddRow
  dsimp only
  rw [miss, hf]
  generalize hB : A.setD x (placeOf o g x) = B
  have hb : ∀ i, i < n → rd B i = placeOf o g i := fun i hi => by
    rw [← hB, rd_setD]
    split
    · next q => rw [q.1]
    · next q => exact rest i hi fun e => q ⟨e.symm, by omega⟩
  have s := invOn_sum B (fun i => !F.contains (rd RS (o + i))) n n 0 0 (Nat.zero_add n)
  have z : ∀ f, sum 0 f = 0 := fun _ => rfl
  rw [z, Nat.add_zero, Nat.zero_add] at s
  have e := inv_free (n := n) (p := placeOf o g) (fun i => !F.contains (rd RS (o + i))) P fun i hi c => by
    dsimp only at c
    rw [Bool.not_eq_false', contains_iff] at c
    unfold placeOf
    rw [hg.fix _ c, (RS_spec (by omega)).2.1]; omega
  dsimp only at s e
  have c : (sum n fun i => if (!F.contains (rd RS (o + i))) = true then sum n (fun j => if i < j then ind ((!F.contains (rd RS (o + j))) = true ∧ rd B j < rd B i) else 0) else 0) =
      sum n fun i => if (!F.contains (rd RS (o + i))) = true then sum n (fun j => if i < j then ind ((!F.contains (rd RS (o + j))) = true ∧ placeOf o g j < placeOf o g i) else 0) else 0 :=
    sum_congr fun i hi => by
      split
      · exact sum_congr fun j hj => by rw [hb i hi, hb j hj]
      · rfl
  rw [c] at s
  refine (Bool.not_eq_true _).mp fun q => ?_
  rw [beq_iff_eq, s] at q
  omega
end Crystal
