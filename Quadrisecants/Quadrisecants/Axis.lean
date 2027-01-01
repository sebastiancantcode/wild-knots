import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five hits on one line

For this seven-edge polygon we check the projection and the Fox coloring
by exact arithmetic. We also work over the reals to exclude alternating
lines other than the x-axis. The knot-theoretic interpretation of the
coloring and the subsequent smoothing are separate arguments.
-/

namespace Quadrisecants.Axis

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

structure Point (α : Type) where
  x : α
  y : α
  z : α
  deriving Repr, DecidableEq

abbrev V := Point Int

def vertex (i : Nat) : V :=
  match i % 7 with
  | 0 => ⟨-1,-1,0⟩
  | 1 => ⟨ 1, 1,0⟩
  | 2 => ⟨ 3,-1,0⟩
  | 3 => ⟨ 5, 1,0⟩
  | 4 => ⟨ 0, 0,1⟩
  | 5 => ⟨ 2, 0,-1⟩
  | _ => ⟨ 4, 0,1⟩

instance : Sub V := ⟨fun a b => ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩⟩

@[simp] lemma sub_x (p q : V) : (p-q).x = p.x - q.x := rfl
@[simp] lemma sub_y (p q : V) : (p-q).y = p.y - q.y := rfl
@[simp] lemma sub_z (p q : V) : (p-q).z = p.z - q.z := rfl

def dir (i : Nat) : V := vertex (i+1) - vertex i

def det (a b c : V) : Int :=
  a.x*(b.y*c.z-b.z*c.y) + a.y*(b.z*c.x-b.x*c.z) + a.z*(b.x*c.y-b.y*c.x)

def edges := List.range 7

theorem consecutive_determinants :
    edges.map (fun i => det (dir i) (dir (i+1)) (dir (i+2))) = [0,8,-12,8,8,-12,8] := by
  decide +kernel

/-! ## Projection along (-5,-1,4) -/

/-- Projected determinant, with both projected coordinates multiplied by four. -/
def wedge (a b : V) : Int :=
  (4*a.x+5*a.z)*(4*b.y+b.z) - (4*a.y+a.z)*(4*b.x+5*b.z)

def pairs := edges.flatMap fun i => (edges.filter (i < ·)).map (i, ·)

def triples := pairs.flatMap fun (i,j) => (edges.filter (j < ·)).map (i,j,·)

theorem no_three_collinear :
    triples.length = 35 ∧ triples.all (fun (i,j,k) =>
      wedge (vertex j - vertex i) (vertex k - vertex i) != 0) = true := by
  decide +kernel

/-- Edge labels, their two parameters, and the first height minus the second. -/
abbrev Crossing := Nat × Nat × Rat × Rat × Rat

def crossing (ij : Nat × Nat) : Option Crossing :=
  let (i,j) := ij
  let w := vertex j - vertex i
  let d := wedge (dir i) (dir j)
  let a := wedge w (dir j)
  let b := wedge w (dir i)
  let t := Rat.divInt a d
  let u := Rat.divInt b d
  if d ≠ 0 ∧ 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 then
    some (i,j,t,u,Rat.divInt (a*(dir i).z-b*(dir j).z-w.z*d) d)
  else none

def crossings := pairs.filterMap crossing

theorem projection_table :
    pairs.length = 21 ∧
    crossings = [(1,3,1/3,8/9,-8/9), (1,5,11/20,3/10,2/5), (1,6,2/3,7/15,-8/15),
                 (2,5,9/16,3/4,-1/2), (2,6,1/2,1/5,-4/5)] := by
  decide +kernel

/-- An event consists of polygon time, the two edge labels and an overpass flag. -/
abbrev Event := Rat × (Nat × Nat) × Bool

def visits (c : Crossing) : List Event :=
  let (i,j,t,u,h) := c
  [(i+t,(i,j),decide (0 < h)), (j+u,(i,j),decide (h < 0))]

def ins {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b::bs => if le a b then a::b::bs else b::ins le a bs

def diagram (cs : List Crossing) : List Event :=
  (cs.flatMap visits).foldr (ins (fun p q => p.1 ≤ q.1)) []

theorem gauss_word :
    (diagram crossings).map Prod.snd =
      [((1,3),false), ((1,5),true), ((1,6),false), ((2,6),false), ((2,5),false),
       ((1,3),true), ((1,5),false), ((2,5),true), ((2,6),true), ((1,6),true)] := by
  rw [projection_table.2]
  decide +kernel

/-- Colors immediately before and after each event in order of traversal. -/
def colors : List (Nat × Nat) :=
  [(0,1),(1,1),(1,2),(2,1),(1,2),(2,2),(2,0),(0,0),(0,0),(0,0)]

def foxCheck (cs : List Crossing) (col : List (Nat × Nat)) : Bool :=
  let ev := diagram cs
  let data := ev.zip col
  col.length == ev.length &&
  col.all (fun (a,b) => a < 3 && b < 3) &&
  col.map Prod.snd == (col.map Prod.fst).rotateLeft 1 &&
  (col.map Prod.fst).eraseDups.length > 1 &&
  (ev.zip ev.tail).all (fun (p,q) => p.1 < q.1) &&
  cs.all fun (i,j,_,_,_) =>
    let pair := data.filter (fun (e,_) => e.2.1 == (i,j))
    match pair.partition (fun (e,_) => e.2.2) with
    | ([(_,a,b)],[(_,c,d)]) => a == b && (2*a)%3 == (c+d)%3
    | _ => false

theorem nonconstant_fox_coloring : foxCheck crossings colors = true := by
  rw [projection_table.2]
  decide +kernel

/-! ## Axis order and alternating markings -/

/-- Polygon edge index, and twice the x-coordinate of its midpoint. -/
def midpointX (i : Nat) : Nat × Int := (i,(vertex i).x + (vertex (i+1)).x)

def axialMidpoints :=
  let onAxis := edges.filter fun i =>
    (vertex i).y + (vertex (i+1)).y == 0 && (vertex i).z + (vertex (i+1)).z == 0
  (onAxis.map midpointX).foldr (ins (fun p q => p.2 ≤ q.2)) []

theorem axis_order : axialMidpoints = [(0,0),(4,2),(1,4),(5,6),(2,8)] := by
  decide +kernel

def chooseFour (xs : List Nat) : List (List Nat) :=
  (List.range xs.length).map (fun i => xs.eraseIdx i)

/-- Cyclic interval between two distinct positions, including the wrap at 0. -/
def between (a x b : Nat) : Bool :=
  if a < b then a < x && x < b else a < x || x < b

/-- For four distinct polygon positions listed in line order, exactly one
of c and d must occur on the forward arc from a to b. -/
def alternating : List Nat → Bool
  | [a,b,c,d] => between a c b != between a d b
  | _ => false

theorem three_markings :
    (chooseFour (axialMidpoints.map Prod.fst)).filter alternating =
      [[4,1,5,2],[0,4,5,2],[0,4,1,5]] := by
  rw [axis_order]
  decide +kernel


/-! ## Excluding other lines, with arbitrary real parameters -/

noncomputable section

abbrev P := Point ℝ

/-- Piecewise affine traversal. The initial vertex is at time 0 and again at 7. -/
def poly (t : ℝ) : P :=
  if t ≤ 3 then
    ⟨2*t-1, if t ≤ 1 then 2*t-1 else if t ≤ 2 then 3-2*t else 2*t-5, 0⟩
  else if t < 4 then ⟨20-5*t,4-t,t-3⟩
  else if t ≤ 6 then ⟨2*t-8,0,if t ≤ 5 then 9-2*t else 2*t-11⟩
  else ⟨34-5*t,6-t,7-t⟩

def affine (p v : P) (s : ℝ) : P :=
  ⟨p.x + s*v.x,p.y + s*v.y,p.z + s*v.z⟩

def realPoint (p : V) : P := ⟨p.x,p.y,p.z⟩

theorem poly_on_edges (i : Nat) (hi : i < 7) (t : ℝ) (lo : 0 ≤ t) (up : t ≤ 1) :
    poly (i+t) = affine (realPoint (vertex i)) (realPoint (dir i)) t := by
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [poly,affine,realPoint,dir,vertex] <;>
    split_ifs <;> simp only [Point.mk.injEq] <;> repeat' first | constructor | linarith

theorem only_axial_times (t : ℝ) :
    (poly t).y = 0 ∧ (poly t).z = 0 ↔
    t = 1/2 ∨ t = 3/2 ∨ t = 5/2 ∨ t = 9/2 ∨ t = 11/2 := by
  constructor
  · unfold poly
    split_ifs <;> simp only <;> rintro ⟨h,k⟩
    all_goals first | left; linarith | right; left; linarith |
      right; right; left; linarith | right; right; right; left; linarith |
      right; right; right; right; linarith
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num [poly]

lemma firstArc {t : ℝ} (ht : t ≤ 3) :
    (poly t).x = 2*t-1 ∧ (poly t).z = 0 := by simp [poly,ht]

lemma lastArc {t : ℝ} (lo : 4 ≤ t) (hi : t ≤ 6) :
    (poly t).x = 2*t-8 ∧ (poly t).y = 0 ∧
    (poly t).z = if t ≤ 5 then 9-2*t else 2*t-11 := by
  simp [poly, show ¬t ≤ 3 by linarith, not_lt.mpr lo, hi]

lemma firstBridge {t : ℝ} (lo : 3 < t) (hi : t < 4) :
    (poly t).x = 20-5*t ∧ (poly t).y = 4-t ∧ (poly t).z = t-3 := by
  simp [poly, not_le.mpr lo, hi]

lemma lastBridge {t : ℝ} (lo : 6 < t) :
    (poly t).x = 34-5*t ∧ (poly t).y = 6-t ∧ (poly t).z = 7-t := by
  simp [poly,show ¬t ≤ 3 by linarith,show ¬t < 4 by linarith, not_le.mpr lo]

/-- The four hits are indexed in increasing polygon time. The two even
indices occupy one end of the ordered line, the two odd indices the other. -/
structure Quad where
  p : P
  v : P
  nonzero : v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0
  t : Fin 4 → ℝ
  s : Fin 4 → ℝ
  dom : ∀ i, 0 ≤ t i ∧ t i < 7
  inc : t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3
  inj : Function.Injective s
  hit : ∀ i, poly (t i) = affine p v (s i)
  alt : (s 0 < s 1 ∧ s 2 < s 1 ∧ s 2 < s 3 ∧ s 0 < s 3) ∨
        (s 1 < s 0 ∧ s 1 < s 2 ∧ s 3 < s 2 ∧ s 3 < s 0)

def LinearCoord (f : P → ℝ) : Prop :=
  ∀ p v s, f (affine p v s) = f p + s * f v

namespace Quad

variable (q : Quad)

/-- Two different parameters in an affine plane force the entire line into it. -/
lemma plane (f : P → ℝ) (hf : LinearCoord f) {i j : Fin 4} (hne : i ≠ j)
    {c : ℝ} (hi : f (poly (q.t i)) = c) (hj : f (poly (q.t j)) = c) :
    ∀ s, f (affine q.p q.v s) = c := by
  rw [q.hit, hf] at hi hj
  have h0 : (q.s i - q.s j) * f q.v = 0 := by rw [sub_mul]; linarith
  have hz := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (q.inj.ne hne))
  intro s
  rw [hf,hz,mul_zero]
  rw [hz,mul_zero] at hi
  exact hi

def Mono3 (x y z : ℝ) : Prop := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

lemma turn {a b c : ℝ} (ht : (a < b ∧ c < b) ∨ (b < a ∧ b < c)) :
    ¬ Mono3 (affine q.p q.v a).x (affine q.p q.v b).x (affine q.p q.v c).x := by
  unfold Mono3 affine
  simp only
  rintro (⟨hab,hbc⟩|⟨hab,hbc⟩)
  all_goals
    rcases ht with ⟨ha,hc⟩|⟨ha,hc⟩
    all_goals
      rcases le_total 0 q.v.x with hv|hv
      · linarith [mul_nonneg (sub_pos.mpr ha).le hv, mul_nonneg (sub_pos.mpr hc).le hv]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha).le hv,
                    mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hc).le hv]

lemma noFirst : ¬ Mono3 (poly (q.t 0)).x (poly (q.t 1)).x (poly (q.t 2)).x := by
  rw [q.hit, q.hit, q.hit]
  exact q.turn (q.alt.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))

lemma noLast : ¬ Mono3 (poly (q.t 1)).x (poly (q.t 2)).x (poly (q.t 3)).x := by
  rw [q.hit, q.hit, q.hit]
  exact q.turn (q.alt.symm.imp (fun h => ⟨h.2.1,h.2.2.1⟩) (fun h => ⟨h.2.1,h.2.2.1⟩))


def InPlane (f : P → ℝ) := ∀ s, f (affine q.p q.v s) = 0

lemma inPlane_hit {f : P → ℝ} (h : q.InPlane f) (i : Fin 4) :
    f (poly (q.t i)) = 0 := by rw [q.hit]; exact h _

/-- On z = 0, at most two consecutive marks can occur in the first planar arc.
The two final marks therefore lie in y = 0. -/
lemma z_implies_y (h : q.InPlane Point.z) : q.InPlane Point.y := by
  obtain ⟨a,b,c⟩ := q.inc
  have ht : 3 < q.t 2 := by
    by_contra! le
    apply q.noFirst
    rw [(firstArc le).1,(firstArc (b.le.trans le)).1,(firstArc (a.le.trans (b.le.trans le))).1]
    exact Or.inl ⟨by linarith, by linarith⟩
  have aux (i : Fin 4) (hi : 3 < q.t i) : (poly (q.t i)).y = 0 := by
    have hz := q.inPlane_hit h i
    have lim := (q.dom i).2
    by_cases low : q.t i < 4
    · linarith [(firstBridge hi low).2.2]
    by_cases high : q.t i ≤ 6
    · exact (lastArc (not_lt.mp low) high).2.1
    · linarith [(lastBridge (not_le.mp high)).2.2]
  exact q.plane Point.y (fun _ _ _ => rfl) (by decide : (2:Fin 4) ≠ 3)
    (aux 2 ht) (aux 3 (ht.trans c))

/-- On y = 0, the second planar arc cannot contain three marks either. -/
lemma y_implies_z (h : q.InPlane Point.y) : q.InPlane Point.z := by
  obtain ⟨a,b,c⟩ := q.inc
  have aux (i : Fin 4) (hi : q.t i < 4 ∨ 6 < q.t i) : (poly (q.t i)).z = 0 := by
    have hy := q.inPlane_hit h i
    rcases hi with lo|hi
    · by_cases small : q.t i ≤ 3
      · exact (firstArc small).2
      · linarith [(firstBridge (not_le.mp small) lo).2.1]
    · linarith [(lastBridge hi).2.1]
  by_cases low : q.t 0 < 4
  · by_cases low' : q.t 1 < 4
    · exact q.plane Point.z (fun _ _ _ => rfl) (by decide : (0:Fin 4) ≠ 1)
        (aux 0 (Or.inl low)) (aux 1 (Or.inl low'))
    by_cases high : 6 < q.t 3
    · exact q.plane Point.z (fun _ _ _ => rfl) (by decide : (0:Fin 4) ≠ 3)
        (aux 0 (Or.inl low)) (aux 3 (Or.inr high))
    exfalso
    apply q.noLast
    rw [(lastArc (not_lt.mp low') (by linarith)).1,
        (lastArc (t := q.t 2) (by linarith) (by linarith)).1,
        (lastArc (by linarith) (not_lt.mp high)).1]
    exact Or.inl ⟨by linarith, by linarith⟩
  · by_cases high : 6 < q.t 2
    · exact q.plane Point.z (fun _ _ _ => rfl) (by decide : (2:Fin 4) ≠ 3)
        (aux 2 (Or.inr high)) (aux 3 (Or.inr (high.trans c)))
    exfalso
    apply q.noFirst
    rw [(lastArc (not_lt.mp low) (by linarith)).1,
        (lastArc (t := q.t 1) (by linarith) (by linarith)).1,
        (lastArc (by linarith) (not_lt.mp high)).1]
    exact Or.inl ⟨by linarith, by linarith⟩


/-- The first bridge lies on x - 5y = 0 and y + z = 1.
Its supporting line can contain no alternating quadruple. -/
lemma firstBridge_unique {i j : Fin 4} (hne : i ≠ j)
    (il : 3 < q.t i) (iu : q.t i < 4) (jl : 3 < q.t j) (ju : q.t j < 4) : False := by
  obtain ⟨ix,iy,iz⟩ := firstBridge il iu
  obtain ⟨jx,jy,jz⟩ := firstBridge jl ju
  have h := q.plane (fun p => p.x - 5*p.y)
    (by intro p v s; simp only [affine]; ring) hne (c := 0)
    (by linarith) (by linarith)
  have k := q.plane (fun p => p.y + p.z)
    (by intro p v s; simp only [affine]; ring) hne (c := 1)
    (by linarith) (by linarith)
  have allX (n : Fin 4) : (poly (q.t n)).x = 20 - 5*q.t n := by
    have a := h (q.s n)
    have b := k (q.s n)
    rw [← q.hit] at a b
    by_cases u : q.t n ≤ 3
    · obtain ⟨x,z⟩ := firstArc u
      linarith only [a,b,x,z]
    by_cases v : q.t n < 4
    · exact (firstBridge (not_le.mp u) v).1
    by_cases w : q.t n ≤ 6
    · obtain ⟨x,y,_⟩ := lastArc (not_lt.mp v) w
      linarith only [a,x,y]
    obtain ⟨x,y,_⟩ := lastBridge (not_le.mp w)
    linarith only [a,x,y]
  apply q.noFirst
  rw [allX,allX,allX]
  exact Or.inr ⟨by linarith only [q.inc.2.1],by linarith only [q.inc.1]⟩

/-- The last bridge lies on x - 5y = 4 and z - y = 1.
Its endpoint at time 7 is represented by the first vertex at time 0. -/
lemma lastBridge_unique {i j : Fin 4} (hne : i ≠ j)
    (il : 6 < q.t i) (jl : 6 < q.t j) : False := by
  obtain ⟨ix,iy,iz⟩ := lastBridge il
  obtain ⟨jx,jy,jz⟩ := lastBridge jl
  have h := q.plane (fun p => p.x - 5*p.y)
    (by intro p v s; simp only [affine]; ring) hne (c := 4)
    (by linarith) (by linarith)
  have k := q.plane (fun p => p.z - p.y)
    (by intro p v s; simp only [affine]; ring) hne (c := 1)
    (by linarith) (by linarith)
  have allX (n : Fin 4) (pos : 0 < q.t n) : (poly (q.t n)).x = 34 - 5*q.t n := by
    have a := h (q.s n)
    have b := k (q.s n)
    rw [← q.hit] at a b
    by_cases u : q.t n ≤ 3
    · obtain ⟨x,z⟩ := firstArc u
      linarith only [a,b,x,z,pos]
    by_cases v : q.t n < 4
    · obtain ⟨x,y,_⟩ := firstBridge (not_le.mp u) v
      linarith only [a,x,y]
    by_cases w : q.t n ≤ 6
    · obtain ⟨x,y,_⟩ := lastArc (not_lt.mp v) w
      linarith only [a,x,y]
    exact (lastBridge (not_le.mp w)).1
  obtain ⟨a,b,c⟩ := q.inc
  have pos := lt_of_le_of_lt (q.dom 0).1 a
  apply q.noLast
  rw [allX 1 pos, allX 2 (pos.trans b), allX 3 (pos.trans (b.trans c))]
  exact Or.inr ⟨by linarith only [c],by linarith only [b]⟩

/-- A line outside both coordinate planes must hit the two bridges
and the second planar arc. Either half of that arc forces a plane
that misses the opposite bridge. -/
lemma coordinate_plane : q.InPlane Point.z := by
  by_contra hz
  have hy : ¬ q.InPlane Point.y := fun h => hz (q.y_implies_z h)
  obtain ⟨a,b,c⟩ := q.inc
  have lo₁ : 3 < q.t 1 := by
    by_contra! h
    exact hz (q.plane Point.z (fun _ _ _ => rfl) (by decide : (0:Fin 4) ≠ 1)
      (firstArc (a.le.trans h)).2 (firstArc h).2)
  have hi₂ : q.t 2 ≤ 6 := by
    by_contra! h
    exact q.lastBridge_unique (by decide : (2:Fin 4) ≠ 3) h (h.trans c)
  have lo₂ : 4 ≤ q.t 2 := by
    by_contra! h
    exact q.firstBridge_unique (by decide : (1:Fin 4) ≠ 2) lo₁ (b.trans h) (lo₁.trans b) h
  obtain ⟨x₂,y₂,z₂⟩ := lastArc lo₂ hi₂
  have hi₁ : q.t 1 < 4 := by
    by_contra! h
    exact hy (q.plane Point.y (fun _ _ _ => rfl) (by decide : (1:Fin 4) ≠ 2)
      (lastArc h (b.le.trans hi₂)).2.1 y₂)
  have lo₃ : 6 < q.t 3 := by
    by_contra! h
    exact hy (q.plane Point.y (fun _ _ _ => rfl) (by decide : (2:Fin 4) ≠ 3)
      y₂ (lastArc (lo₂.trans c.le) h).2.1)
  obtain ⟨x₁,y₁,z₁⟩ := firstBridge lo₁ hi₁
  obtain ⟨x₃,y₃,z₃⟩ := lastBridge lo₃
  split_ifs at z₂
  · have h := q.plane (fun p => p.x + p.z - 4*p.y)
      (by intro p v s; simp only [affine]; ring) (by decide : (1:Fin 4) ≠ 2) (c := 1)
      (by linarith only [x₁,y₁,z₁]) (by linarith only [x₂,y₂,z₂]) (q.s 3)
    rw [← q.hit] at h
    linarith only [h,x₃,y₃,z₃,(q.dom 3).2]
  · have h := q.plane (fun p => p.x - p.z - 4*p.y)
      (by intro p v s; simp only [affine]; ring) (by decide : (2:Fin 4) ≠ 3) (c := 3)
      (by linarith only [x₂,y₂,z₂]) (by linarith only [x₃,y₃,z₃]) (q.s 1)
    rw [← q.hit] at h
    linarith only [h,x₁,y₁,z₁,lo₁]

theorem only_axis :
    ∀ s, (affine q.p q.v s).y = 0 ∧ (affine q.p q.v s).z = 0 :=
  fun s => ⟨q.z_implies_y q.coordinate_plane s,q.coordinate_plane s⟩


/-- Lines are compared by their point sets, independent of orientation
and of the choice of origin or speed. -/
def carrier : Set P := Set.range (affine q.p q.v)

theorem carrier_eq_axis : q.carrier = {w : P | w.y = 0 ∧ w.z = 0} := by
  have h₀ := q.only_axis 0
  have h₁ := q.only_axis 1
  simp only [affine, zero_mul, add_zero, one_mul] at h₀ h₁
  have hx : q.v.x ≠ 0 := by
    rcases q.nonzero with h|h|h
    · exact h
    · exact (h (by linarith [h₀.1,h₁.1])).elim
    · exact (h (by linarith [h₀.2,h₁.2])).elim
  apply Set.ext
  intro w
  constructor
  · rintro ⟨s,rfl⟩
    exact q.only_axis s
  · rcases w with ⟨x,y,z⟩
    rintro ⟨hy,hz⟩
    change y = 0 at hy
    change z = 0 at hz
    subst y z
    let s := (x - q.p.x) / q.v.x
    refine ⟨s,?_⟩
    have he : q.p.x + s*q.v.x = x := by
      unfold s
      rw [div_mul_cancel₀ _ hx]
      ring
    exact (Point.mk.injEq _ _ _ _ _ _).mpr ⟨he,q.only_axis s⟩

end Quad

private lemma four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private def four (a b c d : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- The marking 0415 provides existence. -/
def witness : Quad where
  p := ⟨0,0,0⟩
  v := ⟨1,0,0⟩
  nonzero := Or.inl one_ne_zero
  t := four (1/2) (3/2) (9/2) (11/2)
  s := four 0 2 1 3
  dom i := by rcases four_cases i with rfl|rfl|rfl|rfl <;> norm_num [four]
  inc := by norm_num [four]
  inj := by
    intro i j h
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      rcases four_cases j with rfl|rfl|rfl|rfl <;> norm_num [four] at *
  hit i := by
    rcases four_cases i with rfl|rfl|rfl|rfl <;> norm_num [four,poly,affine]
  alt := by norm_num [four]

/-- Exactly one set of points in space supports alternating markings. -/
theorem unique_alternating_line : ∃! L : Set P, ∃ q : Quad, q.carrier = L := by
  refine ⟨_, ⟨witness,rfl⟩, ?_⟩
  rintro L ⟨q,rfl⟩
  rw [q.carrier_eq_axis, witness.carrier_eq_axis]

end
end Quadrisecants.Axis
