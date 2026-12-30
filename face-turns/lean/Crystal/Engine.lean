import Crystal.Defs
/-! # The linked search

One link joins two stages. The first stage brings home some more pieces, the second one the pieces after them.
A position of a stage is given by the places and the twists of the pieces that the stage has to bring home. It is split in
three numbers: `h` and `l` give the places and some of the twists and name a word, `b` gives the other twists and names a bit
in that word. A level is a set of positions, stored as `level[h][l]`. -/
namespace Crystal
set_option compiler.extract_closed false

/-- `f (n - 1) (... (f 0 a))` -/
@[specialize] def loop {α : Type} (f : Nat → α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f n (loop f n a)
/-- `f (i + r - 1) (... (f i a))`, for long loops -/
@[specialize] def upto {α : Type} (f : Nat → α → α) : (r i : Nat) → α → α
  | 0, _, a => a
  | r + 1, i, a => upto f r (i + 1) (f i a)
/-- Does `p` hold for all numbers below `n`? -/
@[specialize] def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && below n p
@[inline] def rd (A : Array Nat) (i : Nat) : Nat := A.getD i 0

/-- Powers of two from a table: shifts of `Nat` are slow in compiled Lean. -/
def pows : Array Nat := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 2305843009213693952]
@[inline] def pow2 (i : Nat) : Nat := if i < 62 then rd pows i else 2 ^ i

/-! ## Turns -/
/-- One corner is held still. A turn that would move it is done as the opposite turn of everything else, so turn number
`4 * f + k` is `k + 1` fifths of face `f`, followed by a rotation of the whole puzzle if needed. -/
def hold : Nat := 45
def held (m q : Nat) : Nat :=
  let f := m / 4; let k := m % 4 + 1
  let r := times (turn f) k q
  if inLayer f hold then times (rotate f) (5 - k) r else r
/-- Point `q` goes to entry `120 * m + q` under turn number `m`. -/
def TM : Array Nat := Array.ofFn (n := 5760) fun i => held (i.val / 120) (i.val % 120)
def followIn (T : Array Nat) : List Nat → Nat → Nat
  | [], q => q
  | m :: w, q => followIn T w (rd T (120 * m + q))
/-- Where a point goes along a sequence of turn numbers. -/
def follow (w : List Nat) (q : Nat) : Nat := followIn TM w q
/-- The next sticker of the same piece. -/
def nextOf (q : Nat) : Nat :=
  if q < 60 then let a := nb (q / 5) (q % 5); 5 * a + pos (nb (q / 5) (q % 5 + 1)) (ring a)
  else let q := q - 60; let a := nb (q / 5) (q % 5); 60 + 5 * a + pos (q / 5) (ring a)
/-- Smallest sticker of the piece. -/
def least (q : Nat) : Nat := min q (min (nextOf q) (nextOf (nextOf q)))
def reps : List Nat := (List.range 120).filter fun q => least q == q
/-- One sticker of each piece: 20 corners, then 30 edges. -/
def RS : Array Nat := reps.toArray
/-- The number of the piece, or of its place. -/
def CN : Array Nat := Array.ofFn (n := 120) fun q => pos (least q.val) reps
/-- How far the sticker is twisted from the one in `RS`. -/
def TW : Array Nat := Array.ofFn (n := 120) fun q => if q.val = least q.val then 0 else if q.val = nextOf (least q.val) then 1 else 2

/-- Twists count modulo 3 for corners and modulo 2 for edges. -/
def fold (q : Nat) : Nat := if q < 60 then 3 else 2

/-! ## One coordinate: the places of a few pieces of one kind, with or without their twists -/
inductive Tab
  | leaf (t : Array Nat)
  | node (a b : Tab)
instance : Inhabited Tab := ⟨.leaf #[]⟩
@[inline] def Tab.arr : Tab → Array Nat
  | .leaf t => t
  | .node _ _ => #[]
structure Crd where
  N : Nat
  /-- a table made from a map of points -/
  prep : (Nat → Nat) → Tab
  /-- what the map does, by its table -/
  act : Tab → Nat → Nat
  home : Nat
  /-- places in use -/
  places : Nat → List Nat
instance : Inhabited Crd := ⟨⟨1, fun _ => .leaf #[], fun _ _ => 0, 0, fun _ => []⟩⟩

/-- Digits base `n`, last one first. -/
def digits (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => v % n :: digits n k (v / n)
def undigits (n : Nat) : List Nat → Nat
  | [] => 0
  | d :: l => undigits n l * n + d
/-- Look every digit up in `t`. -/
def swapDigits (n : Nat) (t : Array Nat) : (k v : Nat) → Nat
  | 0, _ => 0
  | k + 1, v => swapDigits n t k (v / n) * n + rd t (v % n)
def distinct : List Nat → Bool
  | [] => true
  | d :: l => !l.contains d && distinct l

/-- All rows of `k` digits that name different places, and the number of each. -/
def rows (vals : Array Nat) (n k : Nat) : Array Nat := upto (fun v A => if distinct ((digits n k v).map fun d => rd CN (rd vals d)) then A.push v else A) (n ^ k) 0 #[]
def ranks (n k : Nat) (tup : Array Nat) : Array Nat := upto (fun r A => A.setD (rd tup r) r) tup.size 0 (mkArray (n ^ k) tup.size)
def rowsOK (vals : Array Nat) (n k : Nat) : Bool :=
  let tup := rows vals n k; let rk := ranks n k tup
  below (n ^ k) fun v => !distinct ((digits n k v).map fun d => rd CN (rd vals d)) || (decide (rd rk v < tup.size) && rd tup (rd rk v) == v)
/-- The places of the pieces `pts`. `vals` lists the possible places and `ix` finds them. -/
def tupleCrd (vals ix : Array Nat) (pts : List Nat) : Crd :=
  let n := vals.size; let k := pts.length
  let tup := rows vals n k; let rk := ranks n k tup
  { N := tup.size
    prep := fun f => .leaf (Array.ofFn (n := n) fun d => rd ix (f (rd vals d.val)))
    act := fun t v => rd rk (swapDigits n t.arr k (rd tup v))
    home := rd rk (undigits n (pts.map (rd ix)))
    places := fun v => (digits n k (rd tup v)).map fun d => rd CN (rd vals d) }

def prod (c d : Crd) : Crd :=
  { N := c.N * d.N
    prep := fun f => .node (c.prep f) (d.prep f)
    act := fun t v => match t with
      | .node a b => c.act a (v / d.N) * d.N + d.act b (v % d.N)
      | .leaf _ => 0
    home := c.home * d.N + d.home
    places := fun v => c.places (v / d.N) ++ d.places (v % d.N) }
def one : Crd := ⟨1, fun _ => .leaf #[], fun _ _ => 0, 0, fun _ => []⟩

/-! ## Twists -/
/-- Mixed digits, first one lowest. Digits without a base are left out. -/
def mix : (rad ds : List Nat) → Nat
  | s :: r, d :: ds => d + s * mix r ds
  | _, _ => 0
def size : List Nat → Nat
  | [] => 1
  | s :: r => s * size r
/-- Add digit by digit, without carrying. -/
def add : (rad : List Nat) → (b c : Nat) → Nat
  | [], _, _ => 0
  | s :: r, b, c => (b % s + c % s) % s + s * add r (b / s) (c / s)

/-! ## Stages -/
/-- What describes a stage. -/
structure Spec where
  /-- stickers that are home already -/
  F : List Nat
  /-- Groups of pieces to bring home, each by one sticker. `h` and `l` give the places of those in `H0` and `L0`, the places and
  the twists of those in `H1` and `L1`. The bits are for the twists of `H0` and `L0`. -/
  H0 : List (List Nat)
  H1 : List (List Nat)
  L0 : List (List Nat)
  L1 : List (List Nat)
  /-- Kinds of pieces (0 corners, 1 edges) that are finished here. One piece of the kind is left out: the others decide it. -/
  par : List Nat
  /-- detours: length and words, each turn as one letter -/
  g : List (Nat × String)
def letter (c : Char) : Nat := c.toNat - 35
def chop (n : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, l => if l.isEmpty then [] else l.take n :: chop n r (l.drop n)
def words (n : Nat) (s : String) : List (List Nat) := let l := s.toList.map letter; chop n l.length l
/-- Turns that leave the finished points alone. -/
def Spec.turnsOf (s : Spec) : List Nat := (List.range 48).filter fun m => s.F.all fun q => rd TM (120 * m + q) == q
def Spec.gens (s : Spec) : Array (List Nat) := (s.turnsOf.map ([·]) ++ s.g.bind fun p => words p.1 p.2).toArray

/-- Possible places for pieces of a kind: one sticker of each place, or all stickers. -/
def Spec.places (s : Spec) (tw : Bool) (ty : Nat) : Array Nat :=
  ((List.range 60).filterMap fun i => let q := 60 * ty + i
    if s.F.contains q then none else if !tw && rd TW q != 0 then none else some q).toArray
def indexOf (tw : Bool) (vals : Array Nat) : Array Nat :=
  let A := loop (fun i A => A.setD (rd vals i) i) vals.size (mkArray 120 vals.size)
  if tw then A else Array.ofFn (n := 120) fun q => rd A (rd RS (rd CN q.val))
def Spec.crd (s : Spec) (g : Bool × List Nat) : Crd :=
  let v := s.places g.1 (g.2.headD 0 / 60)
  tupleCrd v (indexOf g.1 v) g.2
def Spec.crds (s : Spec) (l : List (Bool × List Nat)) : Crd :=
  match l with
  | [] => one
  | [p] => s.crd p
  | p :: l => l.foldl (fun c p => prod c (s.crd p)) (s.crd p)
def Spec.gH (s : Spec) : List (Bool × List Nat) := s.H0.map (false, ·) ++ s.H1.map (true, ·)
def Spec.gL (s : Spec) : List (Bool × List Nat) := s.L0.map (false, ·) ++ s.L1.map (true, ·)
def Spec.pH (s : Spec) : List Nat := s.H0.join ++ s.H1.join
def Spec.pL (s : Spec) : List Nat := s.L0.join ++ s.L1.join

/-- Kinds: first piece and number of pieces. -/
def kind (ty : Nat) : Nat × Nat := if ty = 0 then (0, 20) else (20, 30)
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, h => sum n h + h n
/-- Number of pairs in the wrong order. -/
def inv (n : Nat) (p : Nat → Nat) : Nat := sum n fun i => sum i fun j => if p i < p j then 1 else 0
/-- How many numbers `j` of the list have `A[j] < v`, added to `c`. -/
def smaller (A : Array Nat) (v : Nat) : List Nat → Nat → Nat
  | [], c => c
  | j :: l, c => smaller A v l (if rd A j < v then c + 1 else c)
/-- Pairs in the wrong order, counted only among the numbers in a list. -/
def invOn (A : Array Nat) : List Nat → Nat → Nat
  | [], c => c
  | i :: l, c => invOn A l (smaller A (rd A i) l c)
/-- `[a, a + 1, ..., a + r - 1]` -/
def span : (r a : Nat) → List Nat
  | 0, _ => []
  | r + 1, a => a :: span r (a + 1)
def total (A : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total A n + rd A n
/-- Write down that the pieces `a` are at the places `p`. The numbers start at `o`. -/
def put (o : Nat) : (a p : List Nat) → Array Nat → Array Nat
  | t :: a, z :: p, A => put o a p (if o ≤ t then A.setD (t - o) (z - o) else A)
  | _, _, A => A
/-- `A` holds the places of all pieces but `x`, which is at the place that is left. Is the rearrangement odd?
`free` lists the unfinished pieces. -/
def oddRow (n x : Nat) (free : List Nat) (A : Array Nat) : Bool :=
  let A := A.setD x (n * (n - 1) / 2 - (total A n - rd A x))
  invOn A free 0 % 2 == 1

/-- A stage ready for use. -/
structure Stage where
  H : Crd
  L : Crd
  /-- bases of the twists of the first pieces in `H` and in `L` -/
  rH : List Nat
  rL : List Nat
  /-- number of bits -/
  N : Nat
  /-- for each finished kind: first piece, number of pieces, the missing one, and all that are not home before -/
  par : List (Nat × Nat × Nat × List Nat)
  /-- the pieces that are placed -/
  PH : List Nat
  PL : List Nat
  /-- for each `h` the numbers `l` that place no piece where `h` has one already: a row has one word for each of them -/
  U : Array (Array Nat)
  /-- for each `h` and `l`, where `l` stands in that list -/
  C : Array (Array Nat)
/-- Length of row `h`. -/
@[inline] def Stage.nl (S : Stage) (h : Nat) : Nat := (S.U.getD h #[]).size
/-- The number `l` of word `k` in row `h`, and back. -/
@[inline] def Stage.ul (S : Stage) (h k : Nat) : Nat := rd (S.U.getD h #[]) k
@[inline] def Stage.ci (S : Stage) (h l : Nat) : Nat := rd (S.C.getD h #[]) l
/-- Make `U` and `C`. Rows with the same places share their lists. The result is checked by `rowsFit`. -/
def rowLists (H L : Crd) : Array (Array Nat) × Array (Array Nat) :=
  let bad := 2 ^ 60
  let mask := fun (p : List Nat) => if distinct p then p.foldl (fun s d => s + 2 ^ d) 0 else bad
  let mL := Array.ofFn (n := L.N) fun l => mask (L.places l.val)
  let order := (Array.ofFn (n := H.N) fun h => (mask (H.places h.val), h.val)).qsort (fun a b => a.1 < b.1)
  let r := order.foldl (init := (bad + 1, #[], #[], mkArray H.N #[], mkArray H.N #[])) fun (last, u, c, U, C) (key, h) =>
    let (u, c) := if key = last then (u, c) else if key = bad then (#[], #[]) else
      upto (fun l (u, c) => if rd mL l = bad || key &&& rd mL l != 0 then (u, c.push L.N) else (u.push l, c.push u.size)) L.N 0 ((#[], #[]) : Array Nat × Array Nat)
    (key, u, c, U.setD h u, C.setD h c)
  (r.2.2.2.1, r.2.2.2.2)
def Spec.pts (s : Spec) : List Nat := s.pH ++ s.pL
def Spec.missing (s : Spec) (ty : Nat) : Nat :=
  let (o, n) := kind ty
  ((List.range n).find? fun i => !(s.F.contains (rd RS (o + i)) || s.pts.any fun q => rd CN q == o + i)).getD 0
def Spec.stage (s : Spec) : Stage :=
  let rH := s.H0.join.map fold; let rL := s.L0.join.map fold
  let H := s.crds s.gH; let L := s.crds s.gL; let r := rowLists H L
  { H := H, L := L, U := r.1, C := r.2, rH := rH, rL := rL, N := size (rH ++ rL)
    par := s.par.map fun ty => ((kind ty).1, (kind ty).2, s.missing ty, (span (kind ty).2 0).filter fun i => !s.F.contains (rd RS ((kind ty).1 + i)))
    PH := s.pH.map (rd CN), PL := s.pL.map (rd CN) }
/-- How a map twists the piece at place `p`. -/
def twist (f : Nat → Nat) (p : Nat) : Nat := rd TW (f (rd RS p))
/-- What a map adds to the twists of the pieces in `H`, and of those in `L`. -/
def Stage.cH (S : Stage) (f : Nat → Nat) (h : Nat) : Nat := mix S.rH ((S.H.places h).map (twist f))
def Stage.cL (S : Stage) (f : Nat → Nat) (l : Nat) : Nat := size S.rH * mix S.rL ((S.L.places l).map (twist f))
def Stage.add (S : Stage) (b c : Nat) : Nat := Crystal.add (S.rH ++ S.rL) b c

/-! ## Words of bits -/
/-- Table for `pull`: ten blocks of 64 entries. Entry `v` of block `k` collects the `i < n` whose image is a set bit of `v` in block `k`. -/
def pullTab (g : Nat → Nat) (n : Nat) : Array Nat :=
  let one := loop (fun i (A : Array Nat) => A.modify (g i) (· ||| pow2 i)) n (mkArray 60 0)
  let rec block (k : Nat) : (r v : Nat) → Array Nat → Array Nat
    | 0, _, A => A
    | r + 1, v, A =>
      let x := if v = 0 then 0 else
        let j := v.log2
        rd A (64 * k + (v - pow2 j)) ||| rd one (6 * k + j)
      block k r (v + 1) (A.push x)
  loop (fun k A => block k 64 0 A) 10 (Array.mkEmpty 640)
/-- Bit `i` of the result is bit `g i` of `w`. -/
def pull (T : Array Nat) : (r k w : Nat) → Nat → Nat
  | 0, _, _, x => x
  | r + 1, k, w, x => if w = 0 then x else pull T r (k + 64) (w / 64) (x ||| rd T (k + (w &&& 63)))

abbrev Level := Array (Array Nat)
@[inline] def seg (B : Level) (h : Nat) : Array Nat := B.getD h #[]
def tasks {α : Type} [Inhabited α] (n : Nat) (f : Nat → α) : Array α :=
  (Array.ofFn (n := n) fun i => Task.spawn fun _ => f i.val).map Task.get

def clash (a b : List Nat) : Bool := a.any fun p => b.contains p
/-- Every way to place the pieces has its word. -/
def rowsFit (S : Stage) : Bool :=
  let pL := Runtime.markPersistent (Array.ofFn (n := S.L.N) fun l => S.L.places l.val)
  below S.H.N fun h => let p := S.H.places h; let d := distinct p
    decide (S.nl h ≤ S.L.N) && below S.L.N fun l => let q := pL.getD l []
      !d || clash p q || !distinct q || (decide (S.ci h l < S.nl h) && S.ul h (S.ci h l) == l)
/-- All bits that belong to real placements. -/
def free (S : Stage) : Level := let full := 2 ^ S.N - 1; tasks S.H.N fun h => mkArray (S.nl h) full
/-- Turns make even rearrangements only. -/
def dropOdd (S : Stage) (V : Level) (k : Nat × Nat × Nat × List Nat) : Level :=
  let base := Runtime.markPersistent (Array.ofFn (n := k.2.1) fun i => i.val)
  let pL := Runtime.markPersistent (Array.ofFn (n := S.L.N) fun l => S.L.places l.val)
  tasks S.H.N fun h =>
    let A := put k.1 S.PH (S.H.places h) base; let v := seg V h
    Array.ofFn (n := S.nl h) fun j => let w := rd v j.val
      if w = 0 then 0 else if oddRow k.2.1 k.2.2.1 k.2.2.2 (put k.1 S.PL (pL.getD (S.ul h j.val) []) A) then 0 else w
/-- All bits that turns may reach. -/
def valid (S : Stage) : Level := S.par.foldl (dropOdd S) (free S)
def start (S : Stage) : Level :=
  Array.ofFn (n := S.H.N) fun h => if h.val = S.H.home then Array.ofFn (n := S.nl h.val) fun k => if k.val = S.ci h.val S.L.home then 1 else 0 else #[]

/-- What a turn or a detour does to a stage. `h` and `l` hold `64 * x + c`: the new number and what is added to the twists. -/
structure Move where
  c : Nat
  h : Array Nat
  l : Array Nat
instance : Inhabited Move := ⟨⟨0, #[], #[]⟩⟩
def tabOf (f : Nat → Nat) : Array Nat := Array.ofFn (n := 120) fun q => f q.val
def moveH (S : Stage) (f : Nat → Nat) : Array Nat := let t := S.H.prep f; Array.ofFn (n := S.H.N) fun v => S.H.act t v.val * 64 + S.cH f v.val
def moveL (S : Stage) (f : Nat → Nat) : Array Nat := let t := S.L.prep f; Array.ofFn (n := S.L.N) fun v => S.L.act t v.val * 64 + S.cL f v.val
def moves (S : Stage) (g : Array (List Nat)) : Array Move := tasks g.size fun j =>
  let w := g.getD j []; let f := rd (tabOf (follow w))
  { c := w.length, h := moveH S f, l := moveL S f }
/-- One table for each number that can be added. -/
def adders (S : Stage) : Array (Array Nat) := Array.ofFn (n := S.N) fun c => pullTab (fun b => S.add b c.val) S.N

/-- Places in a row that are not full yet. -/
def todo (V out : Array Nat) : (r l : Nat) → Array Nat → Array Nat
  | 0, _, A => A
  | r + 1, l, A => todo V out r (l + 1) (if rd V l = rd out l then A else A.push l)
/-- Use one move on the listed places of a row. `U` lists the numbers `l` of the row, and `C` finds them in the row that the move leads to. -/
def rowMove (A : Array (Array Nat)) (B U C l td : Array Nat) (c : Nat) : (r i : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, i, out =>
    let x := rd td i; let v := rd l (rd U x)
    let w := rd B (rd C (v / 64))
    if w = 0 then rowMove A B U C l td c r (i + 1) out else rowMove A B U C l td c r (i + 1) (out.setD x (pull (A.getD (c + v % 64) #[]) 10 0 w (rd out x)))
/-- `Bs[c]` is the level from which a move of cost `c` leads to the new one. -/
def rowMoves (S : Stage) (A : Array (Array Nat)) (Bs : Array Level) (M : Array Move) (h : Nat) (td : Array Nat) : (r j : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, j, out =>
    if M.size ≤ j then out else
    let m := M.getD j default
    let v := rd m.h h
    let B := seg (Bs.getD m.c #[]) (v / 64)
    rowMoves S A Bs M h td r (j + 1) (if B.size = 0 then out else rowMove A B (S.U.getD h #[]) (S.C.getD (v / 64) #[]) m.l td (v % 64) td.size 0 out)
def rowBlocks (S : Stage) (A : Array (Array Nat)) (Bs : Array Level) (M : Array Move) (V : Array Nat) (h NL : Nat) : (r j : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, j, out =>
    let td := todo V out NL 0 #[]
    if td.size = 0 then out else rowBlocks S A Bs M V h NL r (j + 64) (rowMoves S A Bs M h td 64 j out)
/-- One more turn. `old` is the level before. -/
def spread (S : Stage) (A : Array (Array Nat)) (V : Level) (M : Array Move) (Bs : Array Level) (old : Level) : Level :=
  tasks S.H.N fun h =>
    let o := seg old h
    let o := if o.size = 0 then mkArray (S.nl h) 0 else o
    let o := rowBlocks S A Bs M (seg V h) h (S.nl h) ((M.size + 63) / 64) 0 o
    if o.any (· != 0) then o else #[]
/-- What is new in the level `N`. -/
def fresh (S : Stage) (N old : Level) : Level :=
  tasks S.H.N fun h =>
    let n := seg N h; let o := seg old h
    if o.size = 0 then n else
    let r := Array.ofFn (n := n.size) fun l => rd n l.val ^^^ rd o l.val
    if r.any (· != 0) then r else #[]
/-- Levels `t, t + 1, ...`; those below `lo` are not kept. `old` is level `t`. `Bs[c]` is what is new in level `t + 1 - c`: a move
of cost `c` from anything older was used before. -/
def levels (S : Stage) (A : Array (Array Nat)) (V : Level) (M : Array Move) (lo : Nat) : (n t : Nat) → (Bs : Array Level) → (old : Level) → Array Level → Array Level
  | 0, _, _, old, L => L.push old
  | n + 1, t, Bs, old, L =>
    let L := L.push (if t < lo then #[] else old)
    let N := spread S A V M Bs old
    levels S A V M lo n (t + 1) #[#[], fresh S N old, Bs.getD 1 #[], Bs.getD 2 #[], Bs.getD 3 #[], Bs.getD 4 #[], Bs.getD 5 #[], Bs.getD 6 #[], Bs.getD 7 #[]] N L
def allLevels (S : Stage) (A : Array (Array Nat)) (V : Level) (M : Array Move) (lo n : Nat) : Array Level := levels S A V M lo n 0 #[#[], start S] (start S) #[]

/-! ## The second stage: positions that are still open -/
/-- Rows and their words. -/
structure Open where
  ix : Array Nat
  w : Array Nat
def noOpen : Open := ⟨#[], #[]⟩
instance : Inhabited Open := ⟨noOpen⟩
def openRow (V B : Array Nat) (base : Nat) : (r l : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, l, ⟨ix, w⟩ =>
    let x := rd V l ^^^ rd B l
    openRow V B base r (l + 1) (if x = 0 then ⟨ix, w⟩ else ⟨ix.push (base + l), w.push x⟩)
def openOf (S : Stage) (V B : Level) : Open := upto (fun h R => openRow (seg V h) (seg B h) (h * S.L.N) (S.nl h) 0 R) S.H.N 0 noOpen

/-- Keep only the positions that a map does not bring into `B`. `fh` and `fl` tell what the map does, as in `Move`. -/
@[specialize] def keep (A : Array (Array Nat)) (NL : Nat) (U C : Array (Array Nat)) (B : Level) (fh fl : Nat → Nat) (ix w : Array Nat) : (r j : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, j, ⟨ix', w'⟩ =>
    let i := rd ix j; let x := rd w j
    let a := fh (i / NL); let c := fl (rd (U.getD (i / NL) #[]) (i % NL))
    let u := rd (seg B (a / 64)) (rd (C.getD (a / 64) #[]) (c / 64))
    let y := if u = 0 then x else x &&& (x ^^^ pull (A.getD (a % 64 + c % 64) #[]) 10 0 u 0)
    keep A NL U C B fh fl ix w r (j + 1) (if y = 0 then ⟨ix', w'⟩ else ⟨ix'.push i, w'.push y⟩)

/-! ## The first stage: words that solve it -/
structure Ctx where
  S : Stage
  P : Stage
  g : Array (List Nat)
  M : Array Move
  /-- tables of the second stage -/
  A : Array (Array Nat)
  /-- levels of the first stage, only used to find words -/
  D : Array Level
  /-- levels of the second stage -/
  L : Array Level
  T : Nat
  tries : Nat

@[inline] def inside (S : Stage) (B : Level) (h l b : Nat) : Bool := rd (seg B h) (S.ci h l) / pow2 b % 2 == 1
@[inline] def nextSeed (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
/-- First move, counting from `j`, that leads to a position solvable in the rest of `n` turns. -/
def pick (S : Stage) (M : Array Move) (D : Array Level) (n h l b : Nat) : (r j : Nat) → Option Nat
  | 0, _ => none
  | r + 1, j =>
    let j := if j < M.size then j else 0
    let m := M.getD j default
    if m.c ≤ n && (let u := rd m.h h; let v := rd m.l l; inside S (D.getD (n - m.c) #[]) (u / 64) (v / 64) (S.add b (u % 64 + v % 64))) then some j else pick S M D n h l b r (j + 1)
/-- A random way home in `n` turns, last move first. -/
def walk (X : Ctx) : (r n h l b s : Nat) → List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _ => none
  | r + 1, n, h, l, b, s, p =>
    if n = 0 then some p else
    match pick X.S X.M X.D n h l b X.M.size (s / 65536 % X.M.size) with
    | none => none
    | some j => let m := X.M.getD j default
      let u := rd m.h h; let v := rd m.l l
      walk X r (n - m.c) (u / 64) (v / 64) (X.S.add b (u % 64 + v % 64)) (nextSeed s) (j :: p)
def wordOf (g : Array (List Nat)) (p : List Nat) : List Nat := p.foldl (fun w j => g.getD j [] ++ w) []

/-- Does the map bring the pieces of the first stage home? -/
def solves (S : Stage) (f : Nat → Nat) (h l b : Nat) : Bool := S.H.act (S.H.prep f) h == S.H.home && S.L.act (S.L.prep f) l == S.L.home && S.add b (S.cH f h + S.cL f l) == 0
def invTab (w : List Nat) : Array Nat := loop (fun q A => A.setD (follow w q) q) 120 (mkArray 120 0)
/-- Use the word `w` on the open positions; `iv` undoes the first word. -/
def leaf (X : Ctx) (iv : Array Nat) (h l b : Nat) (w : List Nat) (R : Open) : Open :=
  let U := tabOf (follow w)
  if !(solves X.S (rd U) h l b && decide (w.length ≤ X.T)) then R else
  let B := X.L.getD (X.T - w.length) #[]
  let f := fun q => rd U (rd iv q)
  if R.ix.size > X.P.H.N + X.P.L.N then keep X.A X.P.L.N X.P.U X.P.C B (rd (moveH X.P f)) (rd (moveL X.P f)) R.ix R.w R.ix.size 0 noOpen
  else
    let tH := X.P.H.prep f; let tL := X.P.L.prep f
    keep X.A X.P.L.N X.P.U X.P.C B (fun h => X.P.H.act tH h * 64 + X.P.cH f h) (fun l => X.P.L.act tL l * 64 + X.P.cL f l) R.ix R.w R.ix.size 0 noOpen
/-- Try random words, first of the least length `a`, then longer ones, until nothing is open. -/
def search (X : Ctx) (iv : Array Nat) (a h l b : Nat) : (r n s : Nat) → Open → Open
  | 0, _, _, R => R
  | r + 1, n, s, R => if R.ix.size = 0 then R else
    let e := if n < 8 then 0 else s / 65536 % (min 5 (2 + n / 8))
    let s := nextSeed s
    let R := match walk X (a + e + 1) (a + e) h l b s [] with
      | none => R
      | some p => leaf X iv h l b (wordOf X.g p) R
    search X iv a h l b r (n + 1) (nextSeed (s + 7 * n)) R
/-- Depth of a position of the first stage. -/
def depth (S : Stage) (D : Array Level) (h l b : Nat) : (r a : Nat) → Nat
  | 0, a => a
  | r + 1, a => if inside S (D.getD a #[]) h l b then a else depth S D h l b r (a + 1)
/-- Words for one position of the first stage. `O[t]` lists the positions of the second stage that are not in level `lo + t`. -/
def single (X : Ctx) (O : Array Open) (lo h l b : Nat) : Bool :=
  let a := depth X.S X.D h l b X.D.size 0
  match walk X (a + 1) a h l b (nextSeed (h * 7919 + l * 104729 + b)) [] with
  | none => false
  | some p =>
    let w := wordOf X.g p
    solves X.S (rd (tabOf (follow w))) h l b && decide (w.length ≤ a ∧ a + lo ≤ X.T ∧ X.T - a - lo < O.size) &&
    (search X (invTab w) a h l b X.tries 0 (nextSeed (l * 7919 + h * 104729 + b)) (O.getD (X.T - a - lo) noOpen)).ix.size == 0
/-- All positions of a word. -/
def bits (p : Nat → Bool) : (r w : Nat) → Bool
  | 0, w => w == 0
  | r + 1, w => if w = 0 then true else let i := w.log2; p i && bits p r (w - pow2 i)

/-- One link: every position of the first stage is either solved in at most `d` turns, or it has words that together bring
all positions of the second stage home within `T` turns. The first stage has at most `n1` levels, the second `n2`. -/
def link (s1 s2 : Spec) (T d n1 lo n2 tries : Nat) : Bool :=
  let S := Runtime.markPersistent (s1.stage); let P := Runtime.markPersistent (s2.stage)
  let V := Runtime.markPersistent (valid S); let W := Runtime.markPersistent (valid P)
  let g := Runtime.markPersistent s1.gens
  let M := Runtime.markPersistent (moves S g)
  let D := Runtime.markPersistent (allLevels S (Runtime.markPersistent (adders S)) V M 0 n1)
  let A := Runtime.markPersistent (adders P)
  let L := Runtime.markPersistent (allLevels P A W (Runtime.markPersistent (moves P s2.gens)) lo n2)
  let L := Runtime.markPersistent (upto (fun _ L => L.push (L.getD n2 #[])) (T - n2) 0 L)
  let O := Runtime.markPersistent (tasks (T + 1 - lo) fun t => openOf P W (L.getD (lo + t) #[]))
  let X := Runtime.markPersistent (Ctx.mk S P g M A D L T tries)
  let E := D.getD d #[]
  let R := tasks 1024 fun k => below (S.H.N * S.L.N / 1024 + 1) fun j =>
    let i := j * 1024 + k; let h := i / S.L.N; let l := i % S.L.N
    if i < S.H.N * S.L.N then bits (single X O lo h (S.ul h l)) 64 (rd (seg V h) l ^^^ rd (seg E h) l) else true
  below 1024 fun k => R.getD k false
/-- Is every position of the stage solved in at most `n` turns? -/
def full (s : Spec) (n : Nat) : Bool :=
  let S := Runtime.markPersistent (s.stage); let V := Runtime.markPersistent (valid S)
  let B := (allLevels S (Runtime.markPersistent (adders S)) V (Runtime.markPersistent (moves S s.gens)) n n).getD n #[]
  below S.H.N fun h => below S.L.N fun l => rd (seg V h) l == rd (seg B h) l

def count (V : Level) : Nat := V.foldl (fun s r => r.foldl (fun s w => s + loop (fun i c => c + w / pow2 i % 2) 60 0) s) 0
end Crystal
