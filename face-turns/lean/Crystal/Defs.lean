/-!
# The Pyraminx Crystal

A dodecahedron with faces `0` (top), `1 .. 5` (upper ring), `6 .. 10` (lower ring) and `11` (bottom). `ring v` lists the
faces around `v`, clockwise seen from outside. There are 20 corner pieces with three stickers and 30 edge pieces with two.
The pair `5 * v + i` names two stickers of face `v`:
* `5 * v + i`: the corner sticker between its `i`-th and its `(i+1)`-th neighbour;
* `60 + 5 * v + i`: the edge sticker at its `i`-th neighbour.

The cuts are deep: the layer of a face holds the 5 corners and the 5 edges of that face, and also the 5 edges between two
neighbours of the face. The puzzle has no centres, so a position is solved when it differs from the solved puzzle only by a
rotation of the whole puzzle.
-/
namespace Crystal

def ring : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 6, 7, 2]
  | 2 => [0, 1, 7, 8, 3]
  | 3 => [0, 2, 8, 9, 4]
  | 4 => [0, 3, 9, 10, 5]
  | 5 => [0, 4, 10, 6, 1]
  | 6 => [11, 7, 1, 5, 10]
  | 7 => [11, 8, 2, 1, 6]
  | 8 => [11, 9, 3, 2, 7]
  | 9 => [11, 10, 4, 3, 8]
  | 10 => [11, 6, 5, 4, 9]
  | 11 => [10, 9, 8, 7, 6]
  | _ => []

def pos (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => if a = b then 0 else pos a l + 1
/-- The `i`-th neighbour of `v`, counted round and round. -/
def nb (v i : Nat) : Nat := (ring v).getD (i % 5) 0

/-- The faces of the piece with sticker `q`. -/
def facesOf (q : Nat) : List Nat :=
  if q < 60 then [q / 5, nb (q / 5) (q % 5), nb (q / 5) (q % 5 + 1)] else [(q - 60) / 5, nb ((q - 60) / 5) (q % 5)]
/-- Is the piece with sticker `q` in the layer of face `f`? -/
def inLayer (f q : Nat) : Bool := (facesOf q).contains f || (decide (60 ≤ q) && (facesOf q).all fun a => (ring f).contains a)

/-- Rotate the whole puzzle clockwise by a fifth about face `f`: where face `a` goes. A face that is not next to `f`, and not
opposite, lies between two neighbours of `f`. -/
def carry (f a : Nat) : Nat :=
  if a = f then a
  else if (ring f).contains a then nb f (pos a (ring f) + 1)
  else match (List.range 5).find? (fun i => (ring (nb f i)).contains a && (ring (nb f (i + 1))).contains a) with
    | some i => ((List.range 12).find? fun b => b != f && (ring (nb f (i + 1))).contains b && (ring (nb f (i + 2))).contains b).getD 0
    | none => a
/-- The same for a sticker. -/
def rotate (f q : Nat) : Nat :=
  let v := (if q < 60 then q else q - 60) / 5
  (if q < 60 then 0 else 60) + 5 * carry f v + pos (carry f (nb v (q % 5))) (ring (carry f v))
/-- Turn the layer of face `f` clockwise by a fifth. -/
def turn (f q : Nat) : Nat := if inLayer f q then rotate f q else q

def times (h : Nat → Nat) : Nat → Nat → Nat
  | 0, q => q
  | k + 1, q => h (times h k q)

/-- One move turns the layer of one face by any amount: face and number of fifths. -/
abbrev Turn := Nat × Nat
def go : List Turn → Nat → Nat
  | [], q => q
  | m :: w, q => go w (times (turn m.1) m.2 q)
/-- Rotations of the whole puzzle, one after the other. They are not moves. -/
def goWhole : List Nat → Nat → Nat
  | [], q => q
  | f :: r, q => goWhole r (rotate f q)
def Allowed (w : List Turn) : Prop := ∀ m ∈ w, m.1 < 12 ∧ 1 ≤ m.2 ∧ m.2 < 5
/-- After the moves `g` and then `s`, the puzzle is solved up to a rotation of the whole puzzle. -/
def Solves (g s : List Turn) : Prop := ∃ r : List Nat, (∀ f ∈ r, f < 12) ∧ ∀ q, q < 120 → goWhole r (go s (go g q)) = q
/-- Every position that turns can reach can be solved in `n` moves. -/
def SolvableWithin (n : Nat) : Prop := ∀ g, Allowed g → ∃ s, Allowed s ∧ s.length ≤ n ∧ Solves g s
end Crystal
