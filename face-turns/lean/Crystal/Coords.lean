import Crystal.Points
/-! # What a coordinate says about a position -/
namespace Crystal

/-- `x g` is the value of the coordinate `c` for the position `g`, among the positions in `A`. `pts` are the pieces that
it places, and `Q` is what we know when the coordinate is home. -/
structure Law (A : List Nat → Prop) (c : Crd) (pts : List Nat) (x : List Nat → Nat) (Q : List Nat → Prop) : Prop where
  lt : ∀ g, A g → x g < c.N
  act : ∀ f g h, A g → A h → (∀ q, q < 120 → f (follow g q) = follow h q) → c.act (c.prep f) (x g) = x h
  list : ∀ g, A g → c.places (x g) = pts.map fun t => rd CN (follow g t)
  home : ∀ g, A g → x g = c.home → Q g
theorem Law.places {A c pts x Q} (l : Law A c pts x Q) (g) (h : A g) (p) (hp : p ∈ c.places (x g)) : ∃ t, t ∈ pts ∧ p = rd CN (follow g t) := by
  rw [l.list g h] at hp; obtain ⟨t, a, b⟩ := List.mem_map.1 hp; exact ⟨t, a, b.symm⟩

theorem one_law (A) : Law A one [] (fun _ => 0) (fun _ => True) :=
  ⟨fun _ _ => Nat.one_pos, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial⟩

theorem mul_add_div' {a b c : Nat} (h : b < c) : (a * c + b) / c = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
theorem mul_add_mod' {a b c : Nat} (h : b < c) : (a * c + b) % c = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem mul_add_lt {a b n m : Nat} (h : a < n) (k : b < m) : a * m + b < n * m :=
  calc a * m + b < a * m + m := Nat.add_lt_add_left k _
    _ = (a + 1) * m := (Nat.succ_mul _ _).symm
    _ ≤ n * m := Nat.mul_le_mul_right _ h

theorem prod_law {A c d p1 p2 x1 x2 Q1 Q2} (h1 : Law A c p1 x1 Q1) (h2 : Law A d p2 x2 Q2) (hd : d.home < d.N) :
    Law A (prod c d) (p1 ++ p2) (fun g => x1 g * d.N + x2 g) (fun g => Q1 g ∧ Q2 g) where
  lt g h := mul_add_lt (h1.lt g h) (h2.lt g h)
  act f g h hg hh e := by
    show c.act (c.prep f) ((x1 g * d.N + x2 g) / d.N) * d.N + d.act (d.prep f) ((x1 g * d.N + x2 g) % d.N) = _
    rw [mul_add_div' (h2.lt g hg), mul_add_mod' (h2.lt g hg), h1.act f g h hg hh e, h2.act f g h hg hh e]
  list g hg := by
    show c.places ((x1 g * d.N + x2 g) / d.N) ++ d.places ((x1 g * d.N + x2 g) % d.N) = _
    rw [mul_add_div' (h2.lt g hg), mul_add_mod' (h2.lt g hg), h1.list g hg, h2.list g hg, List.map_append]
  home g hg e := by
    have e : x1 g * d.N + x2 g = c.home * d.N + d.home := e
    have a := congrArg (· / d.N) e; have b := congrArg (· % d.N) e
    dsimp only at a b
    rw [mul_add_div' (h2.lt g hg), mul_add_div' hd] at a
    rw [mul_add_mod' (h2.lt g hg), mul_add_mod' hd] at b
    exact ⟨h1.home g hg a, h2.home g hg b⟩

/-! ## Digits -/
theorem swapDigits_eq {n t F} : ∀ {k v : Nat}, (∀ d ∈ digits n k v, rd t d = F d) → swapDigits n t k v = undigits n ((digits n k v).map F)
  | 0, _, _ => rfl
  | k + 1, v, h => by
    show swapDigits n t k (v / n) * n + rd t (v % n) = undigits n ((digits n k (v / n)).map F) * n + F (v % n)
    rw [swapDigits_eq (k := k) fun d hd => h d (List.mem_cons_of_mem _ hd), h _ (List.mem_cons_self _ _)]
theorem undigits_lt {n} : ∀ {l : List Nat}, (∀ d ∈ l, d < n) → undigits n l < n ^ l.length
  | [], _ => Nat.one_pos
  | d :: l, h => by
    have a := undigits_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show undigits n l * n + d < n ^ (l.length + 1)
    rw [Nat.pow_succ]; exact mul_add_lt a (h d (List.mem_cons_self _ _))
theorem digits_undigits {n} : ∀ {l : List Nat}, (∀ d ∈ l, d < n) → digits n l.length (undigits n l) = l
  | [], _ => rfl
  | d :: l, h => by
    have a := digits_undigits (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have b := h d (List.mem_cons_self _ _)
    show (undigits n l * n + d) % n :: digits n l.length ((undigits n l * n + d) / n) = _
    rw [mul_add_div' b, mul_add_mod' b, a]
theorem contains_iff {l : List Nat} {x} : l.contains x = true ↔ x ∈ l :=
  ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩
theorem distinct_map {f f' : Nat → Nat} : ∀ {l : List Nat}, (∀ s ∈ l, ∀ t ∈ l, f s = f t → f' s = f' t) → distinct (l.map f') = true → distinct (l.map f) = true
  | [], _, _ => rfl
  | d :: l, h, k => by
    simp only [List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true'] at k ⊢
    refine ⟨?_, distinct_map (fun s hs t ht => h s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)) k.2⟩
    apply (Bool.not_eq_true _).mp
    intro c
    apply (Bool.eq_false_iff.1 k.1)
    rw [contains_iff] at c ⊢
    obtain ⟨t, t1, e⟩ := List.mem_map.1 c
    exact List.mem_map.2 ⟨t, t1, h t (List.mem_cons_of_mem _ t1) d (List.mem_cons_self _ _) e⟩

/-! ## Places -/
theorem piece_follow {g s t} (h : Legal g) (hs : s < 120) (ht : t < 120) (e : rd CN (follow g s) = rd CN (follow g t)) : rd CN s = rd CN t := by
  have n1 := piece ht; have n2 := piece n1.lt
  rcases (piece (follow_lt h ht)).same _ (follow_lt h hs) e with c | c | c
  · rw [follow_inj h hs ht c]
  · rw [← follow_nx h ht] at c
    rw [follow_inj h hs n1.lt c]; exact n1.cn
  · rw [← follow_nx h ht, ← follow_nx h n1.lt] at c
    rw [follow_inj h hs n2.lt c]; exact n2.cn.trans n1.cn
/-- The tables of possible places are right for the points of one kind outside `F`. -/
def placesOK (F : List Nat) (ty : Nat) (vals ix : Array Nat) (tw : Bool) : Bool :=
  below 120 fun q => (q / 60 != ty || F.contains q || (decide (rd ix q < vals.size) && decide (rd vals (rd ix q) < 120) &&
    rd vals (rd ix q) == (if tw then q else ref q))) && (tw || rd ix (ref q) == rd ix q)
def ptsOK (F : List Nat) (ty : Nat) (pts : List Nat) : Bool :=
  pts.all (fun t => decide (t < 120) && t / 60 == ty && !F.contains t) && distinct (pts.map (rd CN))

section
variable {F : List Nat}
theorem State.nil : State F [] := ⟨Legal.nil, fun q _ => follow_nil q⟩
theorem State.out {g} (h : State F g) (hF : (F.all fun q => decide (q < 120)) = true) {t} (ht : t < 120) (hn : t ∉ F) : follow g t ∉ F := fun c => by
  have a := h.fix _ c
  have := List.all_eq_true.1 hF _ c
  rw [decide_eq_true_eq] at this
  rw [follow_inj h.legal this ht a] at c
  exact hn c

theorem tuple_law {ty vals ix tw pts} (hF : (F.all fun q => decide (q < 120)) = true) (hv : placesOK F ty vals ix tw = true) (hp : ptsOK F ty pts = true) (hr : rowsOK vals vals.size pts.length = true) :
    ∃ x, Law (State F) (tupleCrd vals ix pts) pts x (fun g => ∀ t ∈ pts, rd CN (follow g t) = rd CN t ∧ (tw = true → follow g t = t)) ∧ x [] = (tupleCrd vals ix pts).home := by
  unfold placesOK at hv
  rw [below_iff] at hv
  unfold ptsOK at hp
  rw [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨p1, p2⟩ := hp
  have p1 : ∀ t ∈ pts, t < 120 ∧ t / 60 = ty ∧ t ∉ F := fun t ht => by
    have := p1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, fun c => Bool.eq_false_iff.1 this.2 (contains_iff.2 c)⟩
  have v1 : ∀ q, q < 120 → q / 60 = ty → q ∉ F → rd ix q < vals.size ∧ rd vals (rd ix q) < 120 ∧ rd vals (rd ix q) = if tw = true then q else ref q := fun q h1 h2 h3 => by
    have := hv q h1
    rw [Bool.and_eq_true] at this
    have := this.1
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (a | a) | a
    · exact absurd h2 a
    · exact absurd (contains_iff.1 a) h3
    · exact ⟨a.1.1, a.1.2, a.2⟩
  have v2 : tw = false → ∀ q, q < 120 → rd ix (ref q) = rd ix q := fun b q hq => by
    have := hv q hq
    rw [Bool.and_eq_true, b, Bool.false_or, beq_iff_eq] at this; exact this.2
  -- places of tracked pieces
  have at' : ∀ {g}, State F g → ∀ t ∈ pts, follow g t < 120 ∧ rd ix (follow g t) < vals.size ∧ rd vals (rd ix (follow g t)) < 120 ∧
      rd vals (rd ix (follow g t)) = if tw = true then follow g t else ref (follow g t) := fun {g} hg t ht => by
    obtain ⟨a, b, c⟩ := p1 t ht
    exact ⟨follow_lt hg.legal a, v1 _ (follow_lt hg.legal a) ((follow_type hg.legal a).trans b) (hg.out hF a c)⟩
  have cn : ∀ {g}, State F g → ∀ t ∈ pts, rd CN (rd vals (rd ix (follow g t))) = rd CN (follow g t) := fun {g} hg t ht => by
    obtain ⟨a, _, _, b⟩ := at' hg t ht
    rw [b]; split
    · rfl
    · exact (piece a).ref_cn
  let raw := fun (g : List Nat) => pts.map fun t => rd ix (follow g t)
  have len : ∀ g, (raw g).length = pts.length := fun g => List.length_map _ _
  have small : ∀ {g}, State F g → ∀ d ∈ raw g, d < vals.size := fun {g} hg d hd => by
    obtain ⟨t, t1, rfl⟩ := List.mem_map.1 hd; exact (at' hg t t1).2.1
  have dist : ∀ {g}, State F g → distinct ((raw g).map fun d => rd CN (rd vals d)) = true := fun {g} hg => by
    show distinct ((pts.map _).map _) = true
    rw [List.map_map]
    refine distinct_map (fun s hs t ht e => ?_) p2
    dsimp only [Function.comp] at e
    rw [cn hg s hs, cn hg t ht] at e
    exact piece_follow hg.legal (p1 s hs).1 (p1 t ht).1 e
  -- the rank tables
  unfold rowsOK at hr
  dsimp only at hr
  rw [below_iff] at hr
  generalize ht : rows vals vals.size pts.length = tup at hr
  generalize hk : ranks vals.size pts.length tup = rk at hr
  have back : ∀ {g}, State F g → rd rk (undigits vals.size (raw g)) < tup.size ∧ digits vals.size pts.length (rd tup (rd rk (undigits vals.size (raw g)))) = raw g := fun {g} hg => by
    have a := undigits_lt (small hg); have b := digits_undigits (small hg)
    rw [len] at a b
    have := hr _ a
    rw [b, dist hg] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1, by rw [this.2, b]⟩
  have crd : tupleCrd vals ix pts = { N := tup.size
                                      prep := fun f => .leaf (Array.ofFn (n := vals.size) fun d => rd ix (f (rd vals d.val)))
                                      act := fun t v => rd rk (swapDigits vals.size t.arr pts.length (rd tup v))
                                      home := rd rk (undigits vals.size (pts.map (rd ix)))
                                      places := fun v => (digits vals.size pts.length (rd tup v)).map fun d => rd CN (rd vals d) } := by
    subst hk; subst ht; rfl
  have hm : rd rk (undigits vals.size (raw [])) = rd rk (undigits vals.size (pts.map (rd ix))) := by
    show rd rk (undigits vals.size (pts.map fun t => rd ix (follow [] t))) = _
    simp only [follow_nil]
  rw [crd]
  refine ⟨fun g => rd rk (undigits vals.size (raw g)), ⟨fun g hg => (back hg).1, fun f g h hg hh e => ?_, fun g hg => ?_, fun g hg e t ht => ?_⟩, hm⟩
  · show rd rk (swapDigits _ (Array.ofFn (n := vals.size) fun d => rd ix (f (rd vals d.val))) _ _) = _
    rw [swapDigits_eq (F := fun d => rd ix (f (rd vals d))) (fun d hd => by rw [(back hg).2] at hd; exact rd_ofFn (small hg d hd)), (back hg).2, List.map_map]
    congr 2
    apply List.map_congr_left
    intro t ht
    show rd ix (f (rd vals (rd ix (follow g t)))) = rd ix (follow h t)
    have pt := p1 t ht
    obtain ⟨a, _, _, b⟩ := at' hg t ht
    rw [b]
    cases tw with
    | true => rw [if_pos rfl, e t pt.1]
    | false =>
      rw [if_neg (by decide)]
      have r := (map_ref hg.legal hh.legal e pt.1).1
      have l := (map_ref hg.legal hh.legal e pt.1).2.2
      rw [← v2 rfl _ l, ← v2 rfl _ (follow_lt hh.legal pt.1)]
      show rd ix (rd RS (rd CN (f (ref (follow g t))))) = rd ix (rd RS (rd CN (follow h t)))
      rw [r]
  · dsimp only
    rw [(back hg).2, List.map_map]
    exact List.map_congr_left fun t t1 => cn hg t t1
  · dsimp only at e
    rw [← hm] at e
    have r := congrArg (fun v => digits vals.size pts.length (rd tup v)) e
    dsimp only at r
    rw [(back hg).2, (back State.nil).2] at r
    have r : rd ix (follow g t) = rd ix (follow [] t) := by
      have := List.map_inj_left.1 r t ht; exact this
    constructor
    · rw [← cn hg t ht, r, cn State.nil t ht, follow_nil]
    · intro c
      have a := (at' hg t ht).2.2.2; have b := (at' State.nil t ht).2.2.2
      rw [if_pos c] at a b
      rw [← a, r, b, follow_nil]
end

/-! ## Twists as bits -/
/-- Every number is smaller than its base, and there is one number for each base. -/
def Fits : (rad ds : List Nat) → Prop
  | [], [] => True
  | s :: r, d :: ds => d < s ∧ Fits r ds
  | _, _ => False
theorem mix_lt : ∀ {rad ds : List Nat}, Fits rad ds → mix rad ds < size rad
  | [], [], _ => Nat.one_pos
  | s :: r, d :: ds, h => by
    have a := mix_lt h.2; have b := h.1
    show d + s * mix r ds < s * size r
    have : s * mix r ds + s ≤ s * size r := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ a
    omega
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem mix_append : ∀ {r1 r2 d1 d2 : List Nat}, Fits r1 d1 → mix (r1 ++ r2) (d1 ++ d2) = mix r1 d1 + size r1 * mix r2 d2
  | [], _, [], _, _ => by show _ = 0 + 1 * _; rw [Nat.zero_add, Nat.one_mul]; rfl
  | s :: r, r2, d :: ds, d2, h => by
    show d + s * mix (r ++ r2) (ds ++ d2) = d + s * mix r ds + s * size r * mix r2 d2
    rw [mix_append h.2, Nat.mul_add, Nat.mul_assoc]; omega
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
theorem Fits.append : ∀ {r1 r2 d1 d2 : List Nat}, Fits r1 d1 → Fits r2 d2 → Fits (r1 ++ r2) (d1 ++ d2)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, k => ⟨h.1, h.2.append k⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim
/-- Extra digits do not count. -/
theorem mix_extra : ∀ {rad ds es : List Nat}, Fits rad ds → mix rad (ds ++ es) = mix rad ds
  | [], [], es, _ => by cases es <;> rfl
  | s :: r, d :: ds, es, h => by show d + s * mix r (ds ++ es) = d + s * mix r ds; rw [mix_extra h.2]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
theorem add_mix {T : Type} {a b c : T → Nat} : ∀ {l : List T} {s : T → Nat}, (∀ t ∈ l, a t < s t ∧ b t < s t ∧ c t = (a t + b t) % s t) →
    add (l.map s) (mix (l.map s) (l.map a)) (mix (l.map s) (l.map b)) = mix (l.map s) (l.map c)
  | [], _, _ => rfl
  | t :: l, s, h => by
    obtain ⟨h1, h2, h3⟩ := h t (List.mem_cons_self _ _)
    have k := add_mix (l := l) (s := s) (a := a) (b := b) (c := c) fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, mix, add]
    have e : ∀ x y, x < s t → (x + s t * y) % s t = x ∧ (x + s t * y) / s t = y := fun x y hx =>
      ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]⟩
    rw [(e _ _ h1).1, (e _ _ h1).2, (e _ _ h2).1, (e _ _ h2).2, k, h3]
theorem mix_zero : ∀ {l : List Nat} {s a : Nat → Nat}, (∀ t ∈ l, a t < s t) → mix (l.map s) (l.map a) = 0 → ∀ t ∈ l, a t = 0
  | [], _, _, _, _, _, h => absurd h (List.not_mem_nil _)
  | u :: l, s, a, k, h, t, ht => by
    have h : a u + s u * mix (l.map s) (l.map a) = 0 := h
    have p := k u (List.mem_cons_self _ _)
    have z := Nat.add_eq_zero_iff.1 h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact z.1
    · refine mix_zero (fun t ht => k t (List.mem_cons_of_mem _ ht)) ?_ t ht
      rcases Nat.mul_eq_zero.1 z.2 with q | q
      · omega
      · exact q
theorem fits_map {T : Type} {s a : T → Nat} : ∀ {l : List T}, (∀ t ∈ l, a t < s t) → Fits (l.map s) (l.map a)
  | [], _ => trivial
  | t :: _, h => ⟨h t (List.mem_cons_self _ _), fits_map fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
end Crystal
