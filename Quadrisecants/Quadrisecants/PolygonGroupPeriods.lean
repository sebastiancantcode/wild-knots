import Quadrisecants.PolygonGroupChain
import Quadrisecants.PolygonGroupBased

/-!
# Detecting loops by abelian characters

Close each oriented edge by chosen reference paths, evaluate an
abelian character, and extend additively to chains. The triangle
relations imply that the result kills all triangle boundaries.
-/

namespace Quadrisecants.PolygonGroup
open Set Finsupp
noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {o x y : U} [CommGroup A] (χ : Class o o →* A)

namespace Period

open Classical

def value (e : E × E) : Additive A :=
  if h : segment ℝ e.1 e.2 ⊆ U then
    let x : U := ⟨e.1, h (left_mem_segment ..)⟩
    let y : U := ⟨e.2, h (right_mem_segment ..)⟩
    Additive.ofMul (χ (Class.based o (Class.edge (show Edge x y from h))))
  else 0

def integral : Chain E →ₗ[ℤ] Additive A := Finsupp.linearCombination ℤ (value χ)

theorem integral_chain (p : Walk x y) :
    integral χ p.chain = Additive.ofMul (χ (Class.based o (Class.mk p))) := by
  induction p with
  | nil x =>
    change integral χ 0 = Additive.ofMul (χ (Class.based o (Class.nil x)))
    rw [map_zero, Class.based_nil, map_one, ofMul_one]
  | @edge x y h =>
    have hs : segment ℝ x.val y.val ⊆ U := h
    rw [Walk.chain, integral, linearCombination_single, one_smul, value, dite_eq_left hs]
    rfl
  | trans p q hp hq =>
    rw [Walk.chain, map_add, hp, hq, Class.mk_trans, Class.based_trans, map_mul, ofMul_mul,
      add_comm]

theorem boundary_zero {c : Chain E} (h : c ∈ boundaries U) : integral χ c = 0 := by
  have le : boundaries U ≤ (integral χ).toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,b,d,sub,rfl⟩
    let V := convexHull ℝ {a,b,d}
    have cv : Convex ℝ V := convex_convexHull _ _
    have ha : a ∈ V := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ V := subset_convexHull ℝ _ (by simp)
    have hd : d ∈ V := subset_convexHull ℝ _ (by simp)
    let x : U := ⟨a,sub ha⟩
    let y : U := ⟨b,sub hb⟩
    let z : U := ⟨d,sub hd⟩
    let e : Edge x y := Edge.of_convex cv sub ha hb
    let f : Edge y z := Edge.of_convex cv sub hb hd
    let g : Edge x z := Edge.of_convex cv sub ha hd
    let p := (Walk.edge e).trans (.edge f)
    let q := Walk.edge g
    have eq : Class.mk p = Class.mk q := Class.eq.mpr (.triangle e f g sub)
    change integral χ (p.chain - q.chain) = 0
    rw [map_sub, integral_chain, integral_chain, eq, sub_self]
  exact le h

theorem based_loop (p : Class o o) : χ (Class.based o p) = χ p := by
  have h : Nonempty (Class o o) := ⟨Class.nil o⟩
  let r := Classical.choice h
  rw [Class.based, dite_eq_left h, dite_eq_left h]
  change χ (r⁻¹ * (p * r)) = χ p
  rw [map_mul, map_inv, map_mul, mul_comm (χ p), inv_mul_cancel_left]

theorem detect (p : Walk o o) (hp : p.chain ∈ boundaries U) : χ (Class.mk p) = 1 := by
  have e := boundary_zero χ hp
  rw [integral_chain, based_loop] at e
  exact congrArg Additive.toMul e

end Period
end
end Quadrisecants.PolygonGroup
