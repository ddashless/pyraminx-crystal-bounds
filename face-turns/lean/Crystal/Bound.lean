import Crystal.Join
/-! # The programs prove what they should -/
namespace Crystal

/-- Every position with the points `F` home can be solved in at most `n` turns. -/
def Cap (F : List Nat) (n : Nat) : Prop :=
  ∀ g, State F g → ∃ v, Legal v ∧ v.length ≤ n ∧ ∀ q, q < 120 → follow (g ++ v) q = q

/-! ## When all pieces of a kind but one are home, the last one is home too -/
theorem sum_mod {s : Nat} (hs : s = 2 ∨ s = 3) {f g h : Nat → Nat} : ∀ {n}, (∀ x, x < n → f x = (g x + h x) % s) → sum n f % s = (sum n g + sum n h) % s
  | 0, _ => rfl
  | n + 1, e => by
    have a := sum_mod hs (n := n) fun x hx => e x (Nat.lt_succ_of_lt hx)
    have b := e n (Nat.lt_succ_self _)
    show (sum n f + f n) % s = (sum n g + g n + (sum n h + h n)) % s
    rcases hs with rfl | rfl <;> omega
/-- The twists that one turn makes add up to nothing. -/
def twistOK (t o n : Nat) : Bool := below 48 fun m => (sum n fun x => rd TW (rd TM (120 * m + rd RS (o + x)))) % fold (60 * t) == 0
theorem twists : (twistOK 0 0 20 && twistOK 1 20 30) = true := by native_decide
structure Kind (t o n : Nat) : Prop where
  ok : kindOK t o n = true
  tw : twistOK t o n = true
theorem kind_of {ty} (h : ty < 2) : Kind ty (kind ty).1 (kind ty).2 := by
  have a := kinds; have b := twists
  rw [Bool.and_eq_true] at a b
  match ty with
  | 0 => exact ⟨a.1, b.1⟩
  | 1 => exact ⟨a.2, b.2⟩
section
variable {t o n : Nat} (K : Kind t o n)
theorem Kind.rep {x} (hx : x < n) : rd RS (o + x) < 120 ∧ rd CN (rd RS (o + x)) = o + x ∧ rd TW (rd RS (o + x)) = 0 ∧ rd RS (o + x) / 60 = t := by
  have h := K.ok
  unfold kindOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, below_iff, beq_iff_eq] at h
  have r := RS_spec (show o + x < 50 by have := h.1.1.1.1; omega)
  exact ⟨r.1, r.2.1, r.2.2.1, h.1.2 x hx⟩
theorem Kind.range {q} (hq : q < 120) (e : q / 60 = t) : o ≤ rd CN q ∧ rd CN q < o + n := by
  have h := K.ok
  unfold kindOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, below_iff, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  exact (h.2 q hq).resolve_left fun c => c e
theorem Kind.at {g} (hg : Legal g) {x} (hx : x < n) : rd CN (follow g (rd RS (o + x))) = o + placeOf o g x := by
  have r := K.rep hx
  have := K.range (follow_lt hg r.1) ((follow_type hg r.1).trans r.2.2.2)
  unfold placeOf; omega
theorem kind_fold {t q : Nat} (h : q / 60 = t) : fold q = fold (60 * t) := fold_type (by omega)
theorem Kind.sum {g} (hg : Legal g) : (sum n fun x => rd TW (follow g (rd RS (o + x)))) % Crystal.fold (60 * t) = 0 := by
  have two : Crystal.fold (60 * t) = 2 ∨ Crystal.fold (60 * t) = 3 := by unfold Crystal.fold; split; exact .inr rfl; exact .inl rfl
  have key : ∀ (u g : List Nat), Legal g → Legal u → (Crystal.sum n fun x => rd TW (follow g (rd RS (o + x)))) % Crystal.fold (60 * t) = 0 →
      (Crystal.sum n fun x => rd TW (follow (g ++ u) (rd RS (o + x)))) % Crystal.fold (60 * t) = 0 := by
    intro u
    induction u with
    | nil => intro g _ _ h; rw [List.append_nil]; exact h
    | cons m u ih =>
      intro g hg hu h
      have hm : Legal [m] := fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head
      have hg' := hg.append hm
      rw [show g ++ m :: u = g ++ [m] ++ u by simp]
      apply ih _ hg' hu.tail
      have e : ∀ q, q < 120 → (fun q => rd TM (120 * m + q)) (follow g q) = follow (g ++ [m]) q := fun q _ => by rw [follow_append, follow_cons, follow_nil]
      rw [sum_mod two (g := fun x => rd TW (follow g (rd RS (o + x)))) (h := fun x => rd TW (rd TM (120 * m + rd RS (o + placeOf o g x)))) fun x hx => by
        have r := K.rep hx
        have a := (map_ref (f := fun q => rd TM (120 * m + q)) hg hg' e r.1).2.1
        rw [kind_fold r.2.2.2] at a
        dsimp only
        rw [a, ← K.at hg hx]; rfl]
      have p := sum_perm (fun y => rd TW (rd TM (120 * m + rd RS (o + y)))) (place_perm K.ok hg).1
      dsimp only at p
      rw [p]
      have w := below_iff.1 K.tw m hu.head
      rw [beq_iff_eq] at w
      rcases two with q | q <;> rw [q] at h w ⊢ <;> omega
  have := key g [] Legal.nil hg (by
    rw [sum_congr (g := fun _ => 0) fun x hx => by rw [follow_nil]; exact (K.rep hx).2.2.1, sum_zero, Nat.zero_mod])
  rw [List.nil_append] at this; exact this
theorem Kind.last {g} (hg : Legal g) {x} (hx : x < n) (h : ∀ i, i < n → i ≠ x → follow g (rd RS (o + i)) = rd RS (o + i)) : follow g (rd RS (o + x)) = rd RS (o + x) := by
  have P := (place_perm K.ok hg).1
  have r := K.rep hx
  have here : placeOf o g x = x := Classical.byContradiction fun c => by
    have l := P.lt x hx
    have e : placeOf o g (placeOf o g x) = placeOf o g x := by
      show rd CN (follow g (rd RS (o + placeOf o g x))) - o = _
      rw [h _ l c, (K.rep l).2.1]; omega
    exact c (P.inj _ _ l hx e)
  have s := sum_change (f := fun i => rd TW (follow g (rd RS (o + i)))) (g := fun _ => 0) hx fun i hi ne => by
    dsimp only; rw [h i hi ne]; exact (K.rep hi).2.2.1
  rw [sum_zero] at s
  dsimp only at s
  have z := K.sum hg
  have l := TW_lt hg r.1
  rw [kind_fold r.2.2.2] at l
  rw [show Crystal.sum n (fun x => rd TW (follow g (rd RS (o + x)))) = rd TW (follow g (rd RS (o + x))) by omega, Nat.mod_eq_of_lt l] at z
  have q := (TW_spec (follow_lt hg r.1)).2 z
  rw [q]; unfold ref; rw [K.at hg hx, here]
end
/-- One sticker of a piece is home, so all are. -/
theorem same_home {g p q} (hg : Legal g) (hp : p < 120) (hq : q < 120) (e : rd CN q = rd CN p) (h : follow g p = p) : follow g q = q := by
  have a := follow_nx hg hp
  rw [h] at a
  rcases (piece hp).same q hq e with c | c | c
  · rw [c]; exact h
  · rw [c]; exact a
  · have b := follow_nx hg (piece hp).lt
    rw [a] at b; rw [c]; exact b

/-! ## From the description of a stage to a model -/
def groupOK (s : Spec) (p : Bool × List Nat) : Bool :=
  let ty := p.2.headD 0 / 60; let v := s.places p.1 ty
  placesOK s.F ty v (indexOf p.1 v) p.1 && ptsOK s.F ty p.2 && rowsOK v v.size p.2.length
def specOK (s : Spec) : Bool :=
  (s.F.all fun q => decide (q < 120)) && gensOK s.F s.gens && s.gH.all (groupOK s) && s.gL.all (groupOK s) &&
  distinct (s.pts.map (rd CN)) && ((s.H0.join ++ s.L0.join).all fun t => rd TW t == 0) &&
  decide (s.stage.N ≤ 60) && (s.par.all fun ty => decide (ty < 2)) && s.stage.par.all (parOK s.F s.pts) && rowsFit s.stage
/-- What the next stage needs: its finished points are home after this one. -/
def nextOK (s : Spec) (F : List Nat) : Bool :=
  F.all fun q => decide (q < 120) && (s.F.contains q || (s.pts.any fun t => rd CN t == rd CN q) || s.par.contains (q / 60))

section
variable {s : Spec}
def AtHome (g : List Nat) (tw : Bool) (t : Nat) : Prop := rd CN (follow g t) = rd CN t ∧ (tw = true → follow g t = t)
abbrev Pts (l : List (Bool × List Nat)) : List Nat := (l.map (·.2)).join

theorem joined : ∀ (a b : List (List Nat)), (a ++ b).join = a.join ++ b.join
  | [], _ => rfl
  | p :: a, b => by rw [List.cons_append, List.join_cons, List.join_cons, joined a b, List.append_assoc]
theorem untag (c : Bool) : ∀ a : List (List Nat), (a.map (c, ·)).map (·.2) = a
  | [] => rfl
  | p :: a => congrArg (p :: ·) (untag c a)
theorem crd_law (hF : (s.F.all fun q => decide (q < 120)) = true) {p} (h : groupOK s p = true) :
    ∃ x Q, Law (State s.F) (s.crd p) p.2 x Q ∧ x [] = (s.crd p).home ∧ ∀ g, Q g → ∀ t ∈ p.2, AtHome g p.1 t := by
  unfold groupOK at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, l, e⟩ := tuple_law hF h.1.1 h.1.2 h.2
  exact ⟨x, _, l, e, fun g q => q⟩
theorem home_lt {A c p x Q} (l : Law A c p x Q) (h : A []) (e : x [] = c.home) : c.home < c.N := e ▸ l.lt _ h
theorem fold_law (hF : (s.F.all fun q => decide (q < 120)) = true) : ∀ (l l0 : List (Bool × List Nat)) (c : Crd) (x : List Nat → Nat) (Q : List Nat → Prop), Law (State s.F) c (Pts l0) x Q → x [] = c.home →
    (∀ q ∈ l, groupOK s q = true) → (∀ g, Q g → ∀ p ∈ l0, ∀ t ∈ p.2, AtHome g p.1 t) →
    ∃ x Q, Law (State s.F) (l.foldl (fun c p => prod c (s.crd p)) c) (Pts (l0 ++ l)) x Q ∧ x [] = (l.foldl (fun c p => prod c (s.crd p)) c).home ∧ ∀ g, Q g → ∀ p ∈ l0 ++ l, ∀ t ∈ p.2, AtHome g p.1 t
  | [], l0, c, x, Q, h, e, _, k => ⟨x, Q, by rw [List.append_nil]; exact h, e, by rw [List.append_nil]; exact k⟩
  | q :: l, l0, c, x, Q, h, e, a, k => by
    obtain ⟨x', Q', h', e', k'⟩ := crd_law hF (a q (List.mem_cons_self _ _))
    have P := prod_law h h' (home_lt h' State.nil e')
    have j : Pts l0 ++ q.2 = Pts (l0 ++ [q]) := by show _ = (List.map _ _).join; rw [List.map_append, joined]; simp
    rw [j] at P
    have := fold_law hF l (l0 ++ [q]) _ _ _ P (by show x [] * _ + x' [] = c.home * _ + _; rw [e, e']) (fun r hr => a r (List.mem_cons_of_mem _ hr)) (fun g ⟨a, b⟩ p hp t ht =>
      (List.mem_append.1 hp).elim (fun hp => k g a p hp t ht) fun hp => by cases List.mem_singleton.1 hp; exact k' g b t ht)
    rw [show l0 ++ q :: l = l0 ++ [q] ++ l by simp]
    exact this
theorem crds_law (hF : (s.F.all fun q => decide (q < 120)) = true) (l : List (Bool × List Nat)) (a : ∀ q ∈ l, groupOK s q = true) :
    ∃ x Q, Law (State s.F) (s.crds l) (Pts l) x Q ∧ x [] = (s.crds l).home ∧ ∀ g, Q g → ∀ p ∈ l, ∀ t ∈ p.2, AtHome g p.1 t := by
  match l with
  | [] => exact ⟨_, _, one_law _, rfl, fun _ _ p h => absurd h (List.not_mem_nil _)⟩
  | p :: l =>
    obtain ⟨x, Q, h, e, k⟩ := crd_law hF (a p (List.mem_cons_self _ _))
    have j : p.2 = Pts [p] := by simp [Pts]
    have := fold_law hF l [p] _ _ _ (j ▸ h) e (fun r hr => a r (List.mem_cons_of_mem _ hr)) (fun g q r hr t ht => by cases List.mem_singleton.1 hr; exact k g q t ht)
    have c : s.crds (p :: l) = l.foldl (fun c p => prod c (s.crd p)) (s.crd p) := by cases l <;> rfl
    rw [c]; exact this

theorem distinct_append : ∀ {a b : List Nat}, distinct (a ++ b) = true → distinct a = true ∧ distinct b = true ∧ ∀ x ∈ a, ∀ y ∈ b, x ≠ y
  | [], b, h => ⟨rfl, h, fun x hx => absurd hx (List.not_mem_nil _)⟩
  | d :: a, b, h => by
    rw [List.cons_append] at h
    unfold distinct at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨i1, i2, i3⟩ := distinct_append h.2
    have n : ∀ x, x ∈ a ++ b → d ≠ x := fun x hx e => Bool.eq_false_iff.1 h.1 (contains_iff.2 (e ▸ hx))
    refine ⟨by
      unfold distinct
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(Bool.not_eq_true _).mp fun c => n d (List.mem_append.2 (.inl (contains_iff.1 c))) rfl, i1⟩, i2, fun x hx y hy => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact n y (List.mem_append.2 (.inr hy))
    · exact i3 x hx y hy

/-- Different pieces are at different places. -/
theorem apart {g} (h : Legal g) {p q : List Nat} (hp : ∀ t ∈ p, t < 120) (hq : ∀ t ∈ q, t < 120) (d : ∀ x ∈ p.map (rd CN), ∀ y ∈ q.map (rd CN), x ≠ y) :
    ∀ a ∈ p, ∀ b ∈ q, rd CN (follow g a) ≠ rd CN (follow g b) := fun a ha b hb e =>
  d _ (List.mem_map.2 ⟨a, ha, rfl⟩) _ (List.mem_map.2 ⟨b, hb, rfl⟩) (piece_follow h (hp a ha) (hq b hb) e)
theorem apart_self {g} (h : Legal g) {p : List Nat} (hp : ∀ t ∈ p, t < 120) (d : distinct (p.map (rd CN)) = true) :
    distinct (p.map fun t => rd CN (follow g t)) = true :=
  distinct_map (fun a ha b hb e => piece_follow h (hp a ha) (hp b hb) e) d

/-- What is home after a stage. -/
def After (s : Spec) (g : List Nat) : Prop := ∀ q, q < 120 → q ∈ s.F ∨ (∃ t ∈ s.pts, rd CN t = rd CN q) ∨ q / 60 ∈ s.par → follow g q = q

theorem model_of (h : specOK s = true) : ∃ M : Model s.F s.stage, gensOK s.F s.gens = true ∧ ∀ g, State s.F g → M.Home g → After s g := by
  unfold specOK at h
  simp only [Bool.and_eq_true, List.all_eq_true (l := s.gH), List.all_eq_true (l := s.gL), List.all_eq_true (l := s.H0.join ++ s.L0.join), List.all_eq_true (l := s.par), List.all_eq_true (l := s.stage.par),
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hF, hG⟩, a1⟩, a2⟩, d⟩, tw⟩, n60⟩, ty⟩, par⟩, fit⟩ := h
  obtain ⟨x, QH, h1, h2, h3⟩ := crds_law hF s.gH a1
  obtain ⟨y, QL, l1, l2, l3⟩ := crds_law hF s.gL a2
  have pts : ∀ a b : List (List Nat), Pts (a.map (false, ·) ++ b.map (true, ·)) = a.join ++ b.join := fun a b => by
    show (List.map _ _).join = _; rw [List.map_append, joined, untag, untag]
  have eH : Pts s.gH = s.H0.join ++ s.H1.join := pts _ _
  have eL : Pts s.gL = s.L0.join ++ s.L1.join := pts _ _
  have lt : ∀ l : List (Bool × List Nat), (∀ q ∈ l, groupOK s q = true) → ∀ t ∈ Pts l, t < 120 := fun l a t ht => by
    obtain ⟨p, p1, p2⟩ := List.mem_join.1 ht
    obtain ⟨p, p3, rfl⟩ := List.mem_map.1 p1
    have := a p p3
    unfold groupOK at this
    dsimp only at this
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    have := this.1.2
    unfold ptsOK at this
    rw [Bool.and_eq_true, List.all_eq_true] at this
    have := this.1 t p2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have lH := lt _ a1; have lL := lt _ a2
  rw [eH] at h1 lH; rw [eL] at l1 lL
  have d' : distinct ((s.H0.join ++ s.H1.join).map (rd CN) ++ (s.L0.join ++ s.L1.join).map (rd CN)) = true := by rw [← List.map_append]; exact d
  obtain ⟨dH, dL, dd⟩ := distinct_append d'
  let M : Model s.F s.stage :=
    { x := x, y := y, qH := s.H0.join, tH := s.H1.join, qL := s.L0.join, tL := s.L1.join, QH := QH, QL := QL, H := h1, L := l1, h0 := h2, l0 := l2
      rH := rfl, rL := rfl, N := rfl, N60 := n60, lH := lH, lL := lL, pH := rfl, pL := rfl, par := par
      dH := fun g hS => apart_self hS.legal lH dH
      dL := fun g hS => apart_self hS.legal lL dL
      dHL := fun g hS => apart hS.legal lH lL dd, fit := fit }
  refine ⟨M, hG, fun g hS ⟨m1, m2, m3⟩ => ?_⟩
  have qH := h3 g (h1.home g hS m1); have qL := l3 g (l1.home g hS m2)
  have hg := hS.legal
  -- the pieces that are only placed are not twisted
  have z : ∀ t ∈ s.H0.join ++ s.L0.join, rd TW (follow g t) = 0 := by
    have m3 : mix (s.stage.rH ++ s.stage.rL) ((s.H0.join ++ s.L0.join).map fun t => rd TW (follow g t)) = 0 := m3
    rw [M.rads] at m3
    exact mix_zero (s := fold) (fun t ht => TW_lt hg (M.small t ht)) m3
  have rep : ∀ t ∈ s.H0.join ++ s.L0.join, t < 120 → rd CN (follow g t) = rd CN t → follow g t = t := fun t ht l e => by
    have a := (TW_spec (follow_lt hg l)).2 (z t ht)
    have b := (TW_spec l).2 (tw t ht)
    rw [a]; unfold ref; rw [e]; exact b.symm
  have side : ∀ (a b : List (List Nat)), (∀ t ∈ a.join, t ∈ s.H0.join ++ s.L0.join) → (∀ p ∈ a.map (false, ·) ++ b.map (true, ·), ∀ t ∈ p.2, AtHome g p.1 t) → ∀ t ∈ a.join ++ b.join, t < 120 → follow g t = t := fun a b sub h t ht l => by
    rcases List.mem_append.1 ht with q | q
    · obtain ⟨p, p1, p2⟩ := List.mem_join.1 q
      exact rep t (sub t q) l (h (false, p) (List.mem_append.2 (.inl (List.mem_map.2 ⟨p, p1, rfl⟩))) t p2).1
    · obtain ⟨p, p1, p2⟩ := List.mem_join.1 q
      exact (h (true, p) (List.mem_append.2 (.inr (List.mem_map.2 ⟨p, p1, rfl⟩))) t p2).2 rfl
  have placed : ∀ t ∈ s.pts, t < 120 ∧ follow g t = t := fun t ht => by
    rcases List.mem_append.1 ht with q | q
    · exact ⟨lH t q, side s.H0 s.H1 (fun t h => List.mem_append.2 (.inl h)) qH t q (lH t q)⟩
    · exact ⟨lL t q, side s.L0 s.L1 (fun t h => List.mem_append.2 (.inr h)) qL t q (lL t q)⟩
  intro q hq c
  rcases c with c | ⟨t, t1, t2⟩ | c
  · exact hS.fix q c
  · exact same_home hg (placed t t1).1 hq t2.symm (placed t t1).2
  · have K := kind_of (ty _ c)
    have p := par _ (List.mem_map.2 ⟨_, c, rfl⟩)
    unfold parOK at p
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff, contains_iff, List.any_eq_true] at p
    obtain ⟨⟨⟨_, hx⟩, _⟩, all⟩ := p
    have most : ∀ i, i < (kind (q / 60)).2 → i ≠ s.missing (q / 60) → follow g (rd RS ((kind (q / 60)).1 + i)) = rd RS ((kind (q / 60)).1 + i) := fun i hi ne => by
      have r := K.rep hi
      rcases all i hi with (a | a) | ⟨t, t1, t2⟩
      · exact absurd a ne
      · exact hS.fix _ a
      · exact same_home hg (placed t t1).1 r.1 (r.2.1.trans t2.symm) (placed t t1).2
    have r := K.range hq rfl
    have i1 : rd CN q - (kind (q / 60)).1 < (kind (q / 60)).2 := by omega
    have b := K.rep i1
    refine same_home hg b.1 hq (by rw [b.2.1]; omega) ?_
    by_cases e : rd CN q - (kind (q / 60)).1 = s.missing (q / 60)
    · rw [e]; exact K.last hg hx most
    · exact most _ i1 e

/-- After a stage, the next one can start. -/
theorem next_state {F} (hn : nextOK s F = true) {g} (hS : State s.F g) (h : After s g) : State F g := by
  unfold nextOK at hn
  rw [List.all_eq_true] at hn
  refine ⟨hS.legal, fun q hq => ?_⟩
  have := hn q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, contains_iff, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨l, (a | a) | a⟩ := this
  · exact h q l (.inl a)
  · exact h q l (.inr (.inl a))
  · exact h q l (.inr (.inr a))
end

/-! ## The runs -/
theorem levels_size {S A V M lo} : ∀ n t Bs old L, (levels S A V M lo n t Bs old L).size = L.size + n + 1
  | 0, _, _, _, L => by unfold levels; rw [Array.size_push]
  | n + 1, t, Bs, old, L => by unfold levels; dsimp only; rw [levels_size n, Array.size_push]; omega

theorem link_ok {s1 s2 F T d n1 lo n2 tries c e} (h1 : specOK s1 = true) (h2 : specOK s2 = true) (k1 : nextOK s1 s2.F = true) (k2 : nextOK s2 F = true)
    (c2 : Cap s2.F c) (c3 : Cap F e) (hd : d + c ≤ T + e) (run : link s1 s2 T d n1 lo n2 tries = true) : Cap s1.F (T + e) := by
  obtain ⟨M, m1, m2⟩ := model_of h1
  obtain ⟨N, n1', n2'⟩ := model_of h2
  intro g hg
  unfold link at run
  dsimp only at run
  simp only [persistent] at run
  generalize hD : allLevels (s1.stage) (adders (s1.stage)) (valid (s1.stage)) (moves (s1.stage) s1.gens) 0 n1 = D at run
  have lD : ∀ i, M.LevelOK i (D.getD i #[]) := fun i => by rw [← hD]; exact M.allLevels m1 i
  generalize hL0 : allLevels (s2.stage) (adders (s2.stage)) (valid (s2.stage)) (moves (s2.stage) s2.gens) lo n2 = L0 at run
  have lL0 : ∀ i, N.LevelOK i (L0.getD i #[]) := fun i => by rw [← hL0]; exact N.allLevels n1' i
  have sL0 : L0.size = n2 + 1 := by rw [← hL0]; unfold allLevels; rw [levels_size]; show 0 + n2 + 1 = _; omega
  generalize hL : upto (fun _ L => L.push (L.getD n2 #[])) (T - n2) 0 L0 = L at run
  have lL : ∀ i, N.LevelOK i (L.getD i #[]) := by
    have := upto_ind (f := fun _ (L : Array Level) => L.push (L.getD n2 #[])) (fun j (L : Array Level) => L.size = n2 + 1 + j ∧ ∀ i, N.LevelOK i (L.getD i #[])) (r := T - n2) (i := 0) (a := L0)
      ⟨sL0, lL0⟩ (fun j L _ _ ⟨a, b⟩ => ⟨by rw [Array.size_push, a]; omega, fun i => by
        rw [getD_push]
        split
        · next c => exact fun g hg h => (b n2 g hg h).mono (by omega)
        · exact b i⟩)
    rw [hL] at this; exact this.2
  have hx := M.H.lt g hg; have row := M.row hg; have hy := Nat.lt_of_lt_of_le row.2.1 row.1
  -- a short way through the first stage
  by_cases q : M.Bit (D.getD d #[]) g
  · obtain ⟨v, v1, v2, v3⟩ := lD d g hg q
    have s := hg.append v1
    obtain ⟨w, w1, w2, w3⟩ := c2 _ (next_state k1 s (m2 _ s v3))
    exact ⟨v ++ w, v1.legal.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩
  -- otherwise it was searched
  have cell := mul_add_lt hx hy
  generalize hi : M.x g * (s1.stage).L.N + M.k g = i at cell
  have r := below_iff.1 run (i % 1024) (Nat.mod_lt _ (by decide))
  rw [getD_tasks (Nat.mod_lt _ (by decide))] at r
  have r := below_iff.1 r (i / 1024) (by omega)
  rw [show i / 1024 * 1024 + i % 1024 = i by omega, if_pos cell, ← hi, mul_add_div' hy, mul_add_mod' hy, row.2.2] at r
  have one := bits_ok r (M.z g) (by
    rw [Nat.testBit_xor]
    have v := M.valid hg
    unfold Model.Bit at v q
    rw [v, (Bool.not_eq_true _).mp q]; rfl)
  let X : Ctx := ⟨s1.stage, s2.stage, s1.gens, moves (s1.stage) s1.gens, adders s2.stage, D, L, T, tries⟩
  obtain ⟨v, v1, v2, v3, v4⟩ := single_ok (X := X) (g := g) M N (fun g hS h => next_state k1 hS (m2 g hS h)) m1 rfl lL (fun t ht => by
    rw [size_tasks] at ht; rw [getD_tasks ht]) hg one
  obtain ⟨w, w1, w2, w3⟩ := c3 _ (next_state k2 v3 (n2' _ v3 v4))
  have v2 : v.length ≤ T := v2
  exact ⟨v ++ w, v1.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩

theorem full_ok {s F n e} (h : specOK s = true) (k : nextOK s F = true) (c : Cap F e) (run : full s n = true) : Cap s.F (n + e) := by
  obtain ⟨M, m1, m2⟩ := model_of h
  intro g hg
  unfold full at run
  dsimp only at run
  simp only [persistent] at run
  have r := (beq_iff_eq _ _).1 (below_iff.1 (below_iff.1 run _ (M.H.lt g hg)) _ (Nat.lt_of_lt_of_le (M.row hg).2.1 (M.row hg).1))
  have b := M.valid hg
  unfold Model.Bit at b
  rw [r] at b
  obtain ⟨v, v1, v2, v3⟩ := M.allLevels m1 n g hg b
  have s := hg.append v1
  obtain ⟨w, w1, w2, w3⟩ := c _ (next_state k s (m2 _ s v3))
  exact ⟨v ++ w, v1.legal.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩
theorem end_cap {F} (h : (below 120 fun q => F.contains q) = true) : Cap F 0 :=
  fun g s => ⟨[], Legal.nil, Nat.le_refl _, fun q hq => by rw [List.append_nil]; exact s.fix q (contains_iff.1 (below_iff.1 h q hq))⟩
theorem Cap.mono {F n m} (h : Cap F n) (l : n ≤ m) : Cap F m := fun g s => let ⟨v, a, b, c⟩ := h g s; ⟨v, a, by omega, c⟩
end Crystal
