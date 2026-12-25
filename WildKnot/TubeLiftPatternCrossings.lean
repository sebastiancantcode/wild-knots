module

public import WildKnot.TubeLiftPattern
public import WildKnot.Fox

@[expose] public section

/-!
# Crossing certificate of the winding-one pattern

The annular coordinates are x (counterclockwise angle in hundredths of a
turn), y (outward radius) and z (toward the viewer). The ordered basis
(angle, radius) is negative in the plane. Thus the planar determinant of the
over tangent followed by the under tangent equals the strip determinant of
the under tangent followed by the over tangent, up to a positive factor.

For the second component use a meridional rectangle with outer and inner
connectors in the annular projection. The outward stroke passes over the
pattern at x = 50 and the return passes under it at x = 55.
-/

open Topology unitInterval

namespace WildKnot.Clasp.Diagram
open Miter Standard TubeLift Pattern
noncomputable section

abbrev Index := Fin 16

def aux : ℕ → Vertex
  | 0 => ⟨50,-30,10,0,0⟩
  | 1 => ⟨50,30,10,0,0⟩
  | 2 => ⟨55,30,-10,0,0⟩
  | 3 => ⟨55,-30,-10,0,0⟩
  | _ => ⟨50,-30,10,0,0⟩

def segment (i : Index) : Edge :=
  if hi : i.val < 12 then edge ⟨i.val,hi⟩ else ⟨aux (i.val-12),aux (i.val-11)⟩

def point (i : Index) (t : I) : Point := (segment i).atDisk t center

def eval (i : Index) (t : I) (L : Vertex → ℤ) : ℝ :=
  blend t (L (segment i).s) (L (segment i).t)

theorem point_eval (i : Index) (t : I) :
    point i t = ⟨eval i t Vertex.x,eval i t Vertex.y,eval i t Vertex.z⟩ := by
  simp [eval,point,Edge.atDisk,interp,Vertex.atDisk,center]

def liftIndex (i : Fin 12) : Index := ⟨i.val,by omega⟩

/-- The first twelve segments agree exactly with the core of our tube. -/
theorem on_core (i : Fin 12) (t : I) :
    let q := point (liftIndex i) t
    (tube.original (axis (time i t))).1 = ((q.x / 100 : ℝ) : Angle) ∧
      (tube.original (axis (time i t))).2.val = yz q := by
  have hs : segment (liftIndex i) = edge i := by simp [segment,liftIndex,i.isLt]
  have eq := eval_patch i t center
  unfold point
  rw [hs]
  exact ⟨congrArg Prod.fst eq,congrArg Subtype.val (congrArg Prod.snd eq)⟩

def dx (i : Index) := (segment i).t.x - (segment i).s.x
def dy (i : Index) := (segment i).t.y - (segment i).s.y
def det (i j : Index) := dx i * dy j - dy i * dx j

/-- The segment parameter is given in thirty-sixths. -/
structure Mark where
  i : Index
  n : ℕ
  deriving DecidableEq

structure Event where
  below : Mark
  above : Mark
  shift : ℤ
  deriving DecidableEq

def event : Arc → Event :=
  ![⟨⟨11,28⟩,⟨12,6⟩,0⟩,
    ⟨⟨1,18⟩,⟨7,18⟩,1⟩,
    ⟨⟨3,24⟩,⟨12,30⟩,-1⟩,
    ⟨⟨5,18⟩,⟨2,18⟩,-1⟩,
    ⟨⟨9,18⟩,⟨12,12⟩,-1⟩,
    ⟨⟨9,30⟩,⟨0,18⟩,0⟩,
    ⟨⟨14,6⟩,⟨3,22⟩,1⟩,
    ⟨⟨14,24⟩,⟨9,21⟩,1⟩,
    ⟨⟨14,30⟩,⟨11,30⟩,0⟩]

def Mark.val (m : Mark) (L : Vertex → ℤ) : ℤ :=
  (36 - (m.n:ℤ)) * L (segment m.i).s + m.n * L (segment m.i).t

def Event.checked (c : Event) : Prop :=
  0 < c.below.n ∧ c.below.n < 36 ∧ 0 < c.above.n ∧ c.above.n < 36 ∧
  c.below.val Vertex.x = c.above.val Vertex.x + 3600*c.shift ∧
  c.below.val Vertex.y = c.above.val Vertex.y ∧
  c.below.val Vertex.z < c.above.val Vertex.z ∧
  det c.below.i c.above.i ≠ 0

instance (c : Event) : Decidable c.checked := by unfold Event.checked; infer_instance

theorem check_event : ∀ a, (event a).checked := by decide +kernel

/-- Between consecutive undercrossings the meridian label is constant.
Coordinates on each component start at its first listed vertex. -/
def label (i : Index) (n : ℕ) : Arc :=
  let s := 36*i.val + n
  if i.val < 12 then
    if s ≤ 54 then 1 else if s ≤ 132 then 2 else if s ≤ 198 then 3 else
    if s ≤ 342 then 4 else if s ≤ 354 then 5 else if s ≤ 424 then 0 else 1
  else
    if s ≤ 510 then 6 else if s ≤ 528 then 7 else if s ≤ 534 then 8 else 6

def Mark.before (m : Mark) := label m.i m.n
def Mark.after (m : Mark) := label m.i (m.n+1)

def Event.signed (c : Event) : Fox.Letter :=
  if 0 < det c.below.i c.above.i then .pos c.above.before else .neg c.above.before

def Event.word (c : Event) : Fox.Word :=
  [.pos c.below.after, c.signed, .neg c.below.before, Fox.inverse c.signed]

theorem read_event (a : Arc) :
    let c := event a
    c.below.before = a ∧ c.below.after = Fox.outgoing a ∧
    c.above.before = c.above.after ∧ c.signed = Fox.over a ∧ c.word = Fox.relator a := by
  fin_cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def apart (i j : Index) (k : ℤ) : Prop :=
  let e := segment i
  let d := segment j
  max e.s.x e.t.x < min d.s.x d.t.x + 100*k ∨
  max d.s.x d.t.x + 100*k < min e.s.x e.t.x ∨
  max e.s.y e.t.y < min d.s.y d.t.y ∨
  max d.s.y d.t.y < min e.s.y e.t.y

instance (i j : Index) (k : ℤ) : Decidable (apart i j k) := by unfold apart; infer_instance

/-- A corner with both segments strictly increasing in a common linear coordinate. -/
def corner (i j : Index) (k : ℤ) : Prop :=
  (segment i).t = moved (segment j).s k ∧
    ((0 < dx i + dy i ∧ 0 < dx j + dy j) ∨ (dx i + dy i < 0 ∧ dx j + dy j < 0) ∨
     (0 < dx i - dy i ∧ 0 < dx j - dy j) ∨ (dx i - dy i < 0 ∧ dx j - dy j < 0))

instance (i j : Index) (k : ℤ) : Decidable (corner i j k) := by unfold corner; infer_instance

def listed (i j : Index) (k : ℤ) : Prop :=
  ∃ a : Arc, i = (event a).below.i ∧ j = (event a).above.i ∧ k = (event a).shift

instance (i j : Index) (k : ℤ) : Decidable (listed i j k) := by unfold listed; infer_instance

def test (i j : Index) (k : ℤ) : Prop :=
  apart i j k ∨ (i = j ∧ k = 0) ∨ corner i j k ∨ corner j i (-k) ∨
    listed i j k ∨ listed j i (-k)

instance (i j : Index) (k : ℤ) : Decidable (test i j k) := by unfold test; infer_instance

theorem check_bounds : ∀ i : Index,
    -110 ≤ min (segment i).s.x (segment i).t.x ∧
    max (segment i).s.x (segment i).t.x ≤ 70 ∧ (dx i ≠ 0 ∨ dy i ≠ 0) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem check_pairs : ∀ i j : Index, ∀ l : Fin 3, test i j ((l.val:ℤ)-1) := by
  decide +kernel

end
end WildKnot.Clasp.Diagram
