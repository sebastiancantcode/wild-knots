module

public import Product.Integral.Cocycle
public import Product.Spatial
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Realizing integral cocycles

A primitive obtained by integrating along straight line segments on a ball
need not be continuous. Its differences from the primitives on overlapping
balls are constant there. The weighted average thus gives a continuous
primitive modulo the integers.
-/

namespace WildKnot.Integral
noncomputable section
open Set Topology Filter unitInterval
open Singular (Simplex)
open Singular.PathModel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def emptySimplex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Simplex E 0 where
  val _ := 0
  cont := continuous_const
  hom _ _ := (smul_zero _).symm

private theorem empty_within (B : Set E) : (emptySimplex E).Within B := by
  intro u hu
  simp at hu

def lineEdge (x y : E) : Simplex E 2 := ((emptySimplex E).cone y).cone x

theorem line_within {B : Set E} (hc : Convex ℝ B) {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (lineEdge x y).Within B := ((empty_within B).cone hc hy).cone hc hx

theorem line_val (x y : E) (t : I) :
    (lineEdge x y).val (interval t).val = (1 - t.val) • x + t.val • y := by
  change (1 - t.val) • x + (t.val • y + (0 : E)) = _
  rw [add_zero]

variable {U : Set E} (c : Chain E 2 →ₗ[ℤ] ℤ)
    (hc : ∀ a ∈ onSet 3 U, c (boundary 2 a) = 0)

include hc in
theorem triangle_add {B : Set E} (hv : Convex ℝ B) (hs : B ⊆ U)
    {x y z : E} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    c (gen (lineEdge x z)) = c (gen (lineEdge x y)) + c (gen (lineEdge y z)) := by
  let T := (lineEdge y z).cone x
  have h := hc (gen T) (onSet_mono hs (gen_mem ((line_within hv hy hz).cone hv hx)))
  rw [boundary_gen,Fin.sum_univ_succ,Fin.sum_univ_two] at h
  simp only [T,lineEdge,Simplex.face_cone_succ,Simplex.face_cone_zero,show (1 : Fin 2) = (0 : Fin 1).succ by rfl] at h
  norm_num at h
  unfold lineEdge
  omega

include hc in
theorem average (ho : IsOpen U) :
    ∃ P : ↥U → ℝ, ∀ x : ↥U, ContinuousAt
      (fun y : ↥U => P y - (c (gen (lineEdge x.val y.val)) : ℝ)) x := by
  classical
  choose r hr hsub using fun x : ↥U => Metric.isOpen_iff.mp ho _ x.property
  let V (i : ↥U) : Set ↥U := Subtype.val ⁻¹' (Metric.ball i.val (r i))
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V
    (fun _ => Metric.isOpen_ball.preimage continuous_subtypeVal)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hr x)⟩)
  let A (x y : ↥U) : ℝ := c (gen (lineEdge x.val y.val))
  let P (x : ↥U) := ∑ i ∈ ρ.finsupport x, ρ i x * A i x
  refine ⟨P,fun x => ?_⟩
  let S := ρ.fintsupport x
  have cont : Continuous (fun y : ↥U => ∑ i ∈ S, ρ i y * A i x) :=
    continuous_finsetSum _ fun i _ => (ρ i).continuous.mul continuous_const
  apply cont.continuousAt.congr_of_eventuallyEq
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  change P y - A x y = _
  have eq : (∑ i ∈ S, ρ i y * A i x) = ∑ i ∈ ρ.finsupport y, ρ i y * A i x := by
    symm
    apply Finset.sum_subset hy
    intro i _ hi
    simp only [ρ.mem_finsupport,Function.mem_support,not_not] at hi
    rw [hi,zero_mul]
  rw [eq,sub_eq_iff_eq_add]
  conv_rhs => rhs; rw [← one_mul (A x y), ← ρ.sum_finsupport (x₀ := y) (mem_univ y),Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hx : x ∈ V i := hρ i ((ρ.mem_fintsupport_iff x i).mp (hy hi))
  have hz : y ∈ V i := hρ i ((ρ.mem_fintsupport_iff y i).mp (ρ.finsupport_subset_fintsupport y hi))
  rw [← mul_add, show A i y = A i x + A x y by
    simp only [A,triangle_add c hc (convex_ball i.val (r i)) (hsub i)
      (Metric.mem_ball_self (hr i)) hx hz,Int.cast_add]]
end
end WildKnot.Integral
