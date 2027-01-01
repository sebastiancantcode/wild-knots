import Quadrisecants.PolygonGroupChart
import Quadrisecants.PolygonGroupBased
import Mathlib.Tactic.Group

/-!
# The covering that separates polygonal classes

Center paths identify each convex chart with one reference fiber.
Moving the endpoint changes each label by the same left factor
on chart intersections. Hence the changes of chart are constant.
-/

namespace Quadrisecants.PolygonGroup
open Set Trace Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (o : U) {x y z : U}

namespace Chart

open Classical

theorem ray (i : Chart U) (hx : x ∈ i.dom) : Edge i.center x :=
  Edge.of_convex i.cv i.sub i.mem hx

def label (i : Chart U) (x : U) : Class o o :=
  if hx : x ∈ i.dom then Class.based o (Class.edge (i.ray hx)) else 1

theorem label_step {i : Chart U} (hx : x ∈ i.dom) (hy : y ∈ i.dom) (h : Edge x y) :
    label o i y = Class.based o (Class.edge h) * label o i x := by
  rw [label, label, dite_eq_left hx, dite_eq_left hy, ← Class.based_trans]
  exact congrArg (Class.based o) (Class.triangle _ _ _ (Triangle.of_convex i.cv i.sub i.mem hx hy)).symm

def change (i j : Chart U) (x : U) (g : Class o o) : Class o o :=
  (label o i x)⁻¹ * label o j x * g

theorem system (op : IsOpen U) : System Chart.dom (change o) := by
  refine ⟨opens, cover op, ?_, ?_, ?_⟩
  · intro i j g
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    apply Eventually.of_forall
    intro b
    let h : Edge a.val b.val := Edge.of_convex i.cv i.sub a.property.1 b.property.1
    change change o i j b.val g = change o i j a.val g
    rw [change, change, label_step o a.property.1 b.property.1 h,
      label_step o a.property.2 b.property.2 h]
    group
  · intro i x _ g
    simp [change]
  · intro i j k x _ _ _ g
    simp [change, mul_assoc]

/-- A single edge may start and end in arbitrary charts. -/
theorem transport_edge (op : IsOpen U) (h : Edge x y) {i j : Chart U}
    (hx : x ∈ i.dom) (hy : y ∈ j.dom) (g : Class o o) :
    (system o op).transport (.mk h.path) hx hy g =
      (label o j y)⁻¹ * Class.based o (Class.edge h) * label o i x * g := by
  obtain ⟨k, hk, hk', path⟩ := contains op h
  have left := (system o op).transport_trans (.refl x) (.mk h.path) hx hk hy g
  rw [Path.Homotopic.Quotient.refl_trans, (system o op).transport_refl] at left
  have right := (system o op).transport_trans (.mk h.path) (.refl y) hk hk' hy
    (change o k i x g)
  rw [Path.Homotopic.Quotient.trans_refl, (system o op).transport_refl,
    (system o op).transport_chart h.path hk hk' path] at right
  rw [left, right, change, change, label_step o hk hk' h]
  group

theorem transport_realize (op : IsOpen U) (p : Class x y) {i j : Chart U}
    (hx : x ∈ i.dom) (hy : y ∈ j.dom) (g : Class o o) :
    (system o op).transport p.realize hx hy g =
      (label o j y)⁻¹ * Class.based o p * label o i x * g := by
  induction p using Class.induction with | step p =>
  induction p generalizing i j g with
  | nil x =>
    change (system o op).transport (.refl x) hx hy g =
      (label o j x)⁻¹ * Class.based o (Class.nil x) * label o i x * g
    rw [(system o op).transport_refl, change, Class.based_nil, mul_one]
  | edge h => exact transport_edge o op h hx hy g
  | @trans x y z p q hp hq =>
    obtain ⟨k, hk⟩ := cover op y
    rw [Class.mk_trans, Class.realize_trans, (system o op).transport_trans _ _ hx hk hy,
      hp hx hk, hq hk hy, Class.based_trans]
    group

end Chart

theorem Class.injective (op : IsOpen U) :
    Function.Injective (Class.realize (x := x) (y := y)) := by
  intro p q h
  obtain ⟨i, hx⟩ := Chart.cover op x
  obtain ⟨j, hy⟩ := Chart.cover op y
  have he := Chart.transport_realize x op p hx hy 1
  rw [h, Chart.transport_realize x op q hx hy] at he
  exact Class.based_injective x ⟨Class.nil x⟩ ⟨p⟩
    (mul_left_cancel (mul_right_cancel (mul_right_cancel he.symm)))

end
end Quadrisecants.PolygonGroup
