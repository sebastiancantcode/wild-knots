import Init

/-!
# A finite certificate for the heptagon

All determinants are integers. We use exact rational edge and line parameters.
The theorems below certify the finite computation, including the projection,
the sign changes, the validity of the coordinate solves and the removal of
duplicate markings. The geometric reduction to these tests and the topological
interpretation of the diagram are separate arguments.
-/

namespace Quadrisecants.Heptagon

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Integer coordinates in three-space. -/
structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

instance : Sub V := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩

def det2 (a b : V) : Int := a.x*b.y - a.y*b.x

def det3 (a b c : V) : Int :=
  det2 a b * c.z + det2 b c * a.z + det2 c a * b.z

def vertex (i : Nat) : V :=
  match i % 7 with
  | 0 => ⟨-3,  4,  9⟩
  | 1 => ⟨-7, -5,  3⟩
  | 2 => ⟨ 1,  5,  0⟩
  | 3 => ⟨-1, -8, -2⟩
  | 4 => ⟨-3,  2,  1⟩
  | 5 => ⟨-1,  2,  1⟩
  | _ => ⟨-4,  6, -5⟩

def dir (i : Nat) : V := vertex (i+1) - vertex i

def indices : List Nat := List.range 7

def pairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun i => (xs.filter (i < ·)).map fun j => (i,j)

def triples : List (Nat × Nat × Nat) :=
  (pairs indices).flatMap fun (i,j) =>
    (indices.filter (j < ·)).map fun k => (i,j,k)

def quadruples : List (Nat × Nat × Nat × Nat) :=
  triples.flatMap fun (i,j,k) =>
    (indices.filter (k < ·)).map fun l => (i,j,k,l)

def volume (i j k l : Nat) : Int :=
  det3 (vertex j - vertex i) (vertex k - vertex i) (vertex l - vertex i)

def noncollinearXY (ijk : Nat × Nat × Nat) : Bool :=
  let (i,j,k) := ijk
  det2 (vertex j - vertex i) (vertex k - vertex i) != 0

def noncoplanar (ijkl : Nat × Nat × Nat × Nat) : Bool :=
  let (i,j,k,l) := ijkl
  volume i j k l != 0

def hasNeighbors (ijkl : Nat × Nat × Nat × Nat) : Bool :=
  let (i,j,k,l) := ijkl
  j == i+1 || k == j+1 || l == k+1 || i+7 == l+1

theorem general_position :
    triples.length = 35 ∧ quadruples.length = 35 ∧
    triples.all noncollinearXY = true ∧ quadruples.all noncoplanar = true ∧
    quadruples.all hasNeighbors = true := by decide +kernel

/-! ## The planar projection -/

def interior (t : Rat) : Bool := 0 < t && t < 1

/-- The two edge labels, their parameters and the signed difference of heights. -/
abbrev Crossing := Nat × Nat × Rat × Rat × Rat

def crossing (ij : Nat × Nat) : Option Crossing :=
  let (i,j) := ij
  let w := vertex j - vertex i
  let d := det2 (dir i) (dir j)
  let a := det2 w (dir j)
  let b := det2 w (dir i)
  let t := Rat.divInt a d
  let s := Rat.divInt b d
  if d != 0 && interior t && interior s then
    some (i,j,t,s,Rat.divInt (a*(dir i).z - b*(dir j).z - w.z*d) d)
  else none

def crossings : List Crossing := (pairs indices).filterMap crossing

theorem projection_table :
    crossings = [(1,3,27/50,21/25,43/50), (1,4,7/10,4/5,-1/10),
                 (1,5,45/62,2/31,13/62)] := by decide +kernel

def insertBy {α : Type} (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if before x y then x::y::ys else y::insertBy before x ys

def sortBy {α : Type} (xs : List α) (before : α → α → Bool) : List α :=
  xs.foldr (insertBy before) []

/-- Read along the polygon, with a Boolean recording an overpass. -/
def word (xs : List Crossing) : List (Nat × Bool) :=
  let events := xs.flatMap fun (i,j,t,s,z) =>
    [(i,t,j,decide (0 < z)), (j,s,j,decide (z < 0))]
  let sorted := sortBy events fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  sorted.map fun e => e.2.2

theorem gauss_word :
    word crossings = [(3,true), (4,false), (5,true), (3,false), (4,true), (5,false)] := by
  rw [projection_table]
  decide +kernel

/-! ## Intersections with the plane through three consecutive vertices -/

def T (i j : Nat) : Int := volume i (i+1) (i+2) j

def changes (i : Nat) : List Nat :=
  indices.filter fun j => T i j * T i (j+1) < 0

theorem determinant_table :
    (indices.map fun i => [3,4,5,6].map fun offset => T i (i+offset)) =
      [[542,-136,38,-655], [86,-32,737,-542], [-38,335,-348,-86],
       [144,-148,-82,38], [88,-68,28,-144], [-512,194,-366,-88],
       [655,1063,236,512]] := by
  decide +kernel

theorem sign_changes :
    indices.map changes = [[3,4,5], [4,5,6], [5,6], [1,6], [0,1,2], [1,2], []] := by
  decide +kernel

/-- A candidate consists of the corner edges i and i+1 and two crossing edges k,l. -/
abbrev Candidate := Nat × Nat × Nat

def candidates : List Candidate :=
  indices.flatMap fun i => (pairs (changes i)).map fun kl => (i,kl)

theorem candidate_table :
    candidates = [(0,3,4),(0,3,5),(0,4,5),(1,4,5),(1,4,6),(1,5,6),
                  (2,5,6),(3,1,6),(4,0,1),(4,0,2),(4,1,2),(5,1,2)] := by
  decide +kernel

/-! ## Solving in the plane and checking the answer in three dimensions -/

structure P where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

def embed (a : V) : P := ⟨Rat.ofInt a.x, Rat.ofInt a.y, Rat.ofInt a.z⟩

instance : Sub P := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩

def along (a u : P) (t : Rat) : P :=
  ⟨a.x + t*u.x, a.y + t*u.y, a.z + t*u.z⟩

def edge (j : Nat) (t : Rat) : P := along (embed (vertex j)) (embed (dir j)) t

def wedge (a b : P) : Rat := a.x*b.y - a.y*b.x

def cut (i j : Nat) : Rat := Rat.divInt (T i j) (T i j - T i (j+1))

/-- The equation is edge j t = a + q u. The two unknowns are returned in this order. -/
def solve (a u : P) (j : Nat) : Rat × Rat :=
  let w := embed (vertex j) - a
  let d := embed (dir j)
  let den := wedge d u
  (-wedge w u / den, -wedge w d / den)

/-- Check nonsingularity, avoid both endpoints and test all three coordinates. -/
def solveOK (a u : P) (j : Nat) : Bool :=
  let (t,q) := solve a u j
  wedge (embed (dir j)) u != 0 && t != 0 && t != 1 && edge j t == along a u q

def cutOK (i j : Nat) : Bool :=
  let t := cut i j
  let s := Rat.ofInt (T i j)
  let r := Rat.ofInt (T i (j+1))
  s != r && interior t && (1-t)*s + t*r == 0

def candidateOK (c : Candidate) : Bool :=
  let (i,k,l) := c
  let a := edge k (cut i k)
  let u := edge l (cut i l) - a
  let q := (solve a u i).2
  let q' := (solve a u (i+1)).2
  cutOK i k && cutOK i l && solveOK a u i && solveOK a u (i+1) &&
    q != q' && q != 0 && q != 1 && q' != 0 && q' != 1

theorem all_solves_checked : candidates.all candidateOK = true := by
  rw [candidate_table]
  decide +kernel

/-- Corner-edge parameters, including those for the rejected candidates. -/
def cornerParameters (c : Candidate) : Rat × Rat :=
  let (i,k,l) := c
  let a := edge k (cut i k)
  let u := edge l (cut i l) - a
  ((solve a u i).1, (solve a u (i+1)).1)

theorem parameter_table :
    candidates.map cornerParameters =
      [(74/33,41/60), (3046/1839,1207/1587), (22/39,17/24),
       (17/24,7/43), (12896/18683,5787/13544), (256/353,97/280),
       (97/280,183/139), (7757/5858,1899/2786), (68/87,38/693),
       (3904/3321,-1166/29855), (43/59,32/769), (32/769,737/1279)] := by
  rw [candidate_table]
  decide +kernel

/-- A position on the polygon stores both the edge and its exact parameter. -/
abbrev Hit := Nat × Rat
abbrev Marking := List Hit

/-- Keep the two corner hits only if they lie in the edges. Then read off
all four marked positions by sorting on the parameter of the line. -/
def accepted (c : Candidate) : Option Marking :=
  let (i,k,l) := c
  let s := cut i k
  let r := cut i l
  let a := edge k s
  let u := edge l r - a
  let (t,q) := solve a u i
  let (t',q') := solve a u (i+1)
  if interior t && interior t' then
    let marks := [(q, i,t), (q', (i+1)%7,t'), (0, k,s), (1, l,r)]
    some ((sortBy marks fun x y => x.1 < y.1).map Prod.snd)
  else none

def rows : List Marking := candidates.filterMap accepted

theorem accepted_orders :
    rows.map (List.map Prod.fst) =
      [[0,4,1,5],[4,1,5,2],[2,1,4,6],[2,5,1,6],[0,4,1,5],[4,1,5,2],[6,1,5,2]] := by
  rw [rows, candidate_table]
  decide +kernel

/-- Compare all four exact marked positions, allowing reversal of the line.
This keeps the orientation in which a marking first appears. -/
def deduplicate : List Marking → List Marking
  | [] => []
  | m::ms => m :: (deduplicate ms).filter (fun n => n != m && n.reverse != m)

def markings : List Marking := deduplicate rows

def m0415 : Marking := [(0,22/39),(4,68/87),(1,17/24),(5,38/693)]
def m4152 : Marking := [(4,43/59),(1,17/24),(5,32/769),(2,7/43)]
def m2146 : Marking := [(2,5787/13544),(1,12896/18683),(4,43/59),(6,737/1279)]
def m2516 : Marking := [(2,97/280),(5,32/769),(1,256/353),(6,737/1279)]

theorem all_markings : markings = [m0415,m4152,m2146,m2516] := by
  rw [markings, rows, candidate_table]
  decide +kernel

/-- Is x on the open cyclic interval from a to b in edge order? -/
def cyclicBetween (a x b : Nat) : Bool :=
  if a < b then a < x && x < b else a < x || x < b

/-- On four distinct edges, exactly one of c,d must occur between a,b. -/
def alternating : Marking → Bool
  | [(a,_),(b,_),(c,_),(d,_)] => cyclicBetween a c b != cyclicBetween a d b
  | _ => false

theorem alternating_markings : markings.filter alternating = [m0415,m4152] := by
  rw [all_markings]
  decide +kernel

theorem alternating_count : (markings.filter alternating).length = 2 := by
  rw [alternating_markings]
  rfl

end Quadrisecants.Heptagon
