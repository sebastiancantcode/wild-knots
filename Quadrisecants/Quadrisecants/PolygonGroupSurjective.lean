import Quadrisecants.PolygonGroupWeight
import Quadrisecants.PolygonGroupChart

/-!
# A based loop for each polygonal cycle

Connect the basepoint to each vertex by a reference walk. The sum
of all correction terms is the evaluation of the references on the
boundary and vanishes on a cycle.
-/

namespace Quadrisecants.PolygonGroup
open Finsupp
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (o : U)

private def image : AddSubgroup (Relative U) where
  carrier := {q | ∃ p : Class o o, p.weight = q}
  zero_mem' := ⟨Class.nil o, Class.weight_nil o⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p.trans q, p.weight_trans q⟩
  neg_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.reverse, p.weight_reverse⟩

open Classical

variable {o} (r : ∀ x : U, Class o x)

private def potential (a : E) : Relative U :=
  if ha : a ∈ U then (r ⟨a,ha⟩).weight else 0

private def close : Chain E →+ Relative U :=
  reduce U + ((linearCombination ℤ (potential r)).comp boundary).toAddMonoidHom

private theorem close_unit {x y : E} (h : segment ℝ x y ⊆ U) :
    close r (single (x,y) 1) ∈ image o := by
  have hx := h (left_mem_segment ..)
  have hy := h (right_mem_segment ..)
  let p := Class.edge (show Edge (⟨x,hx⟩ : U) ⟨y,hy⟩ from h)
  refine ⟨((r _).trans p).trans (r _).reverse, ?_⟩
  change _ = reduce U (single (x,y) 1) +
    linearCombination ℤ (potential r) (boundary (single (x,y) 1))
  rw [boundary_single, map_sub, linearCombination_single, linearCombination_single,
    one_smul, one_smul, Class.weight_trans, Class.weight_trans, Class.weight_reverse]
  simp only [potential, dite_eq_left hx, dite_eq_left hy, p, Class.weight_edge]
  abel

private theorem close_supported {c : Chain E} (h : Supported U c) : close r c ∈ image o := by
  rw [← sum_single c, map_finsuppSum, Finsupp.sum]
  apply AddSubgroup.sum_mem
  intro e he
  have eq : single e (c e) = c e • (single e 1 : Chain E) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [eq, map_zsmul]
  exact (image o).zsmul_mem (close_unit r (h e (mem_support_iff.mp he))) _

variable (o)

theorem Class.homology_surjective (op : IsOpen U) (pc : IsPathConnected U) :
    Function.Surjective (Class.homology (x := o)) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  have reach (x : U) : ∃ p : Class o x, p.realize =
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o x) :=
    Class.surjective op _
  let r (x : U) := (reach x).choose
  intro v
  obtain ⟨c, rfl⟩ := (model E).mk_surjective U v
  have zero : boundary c.val = 0 := c.property.2
  have eq : close r c.val = reduce U c.val := by
    change reduce U c.val + linearCombination ℤ (potential r) (boundary c.val) = _
    rw [zero, map_zero, add_zero]
  have hi := close_supported r (c := c.val) c.property.1
  rw [eq] at hi
  obtain ⟨p,hp⟩ := hi
  exact ⟨p, (p.homology_eq c).mpr hp⟩

end
end Quadrisecants.PolygonGroup
