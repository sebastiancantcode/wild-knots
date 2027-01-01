import Quadrisecants.CutLabels
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel

/-!
# The affine action after deleting labels

The map from free coordinates to the permutation module of left cosets
is equivariant and has augmentation one. It therefore gives a nonempty
finite set of cosets invariant under each vertex stabilizer.
-/

namespace Quadrisecants.CutLabels
open Projective Rank
noncomputable section

variable {G H : Type*} [Group G] [Group H]
  (φ : G →* H) (J : Subgroup H)

/-- Permute the point masses by left multiplication. -/
def translate (h : H) : ((H ⧸ J) →₀ ℚ) →+ ((H ⧸ J) →₀ ℚ) :=
  Finsupp.mapDomain.addMonoidHom (fun x => h • x)

theorem translate_single (h : H) (x : H ⧸ J) (a : ℚ) :
    translate J h (Finsupp.single x a) = Finsupp.single (h • x) a :=
  Finsupp.mapDomain_single

theorem translate_apply (h : H) (v : (H ⧸ J) →₀ ℚ) (x : H ⧸ J) :
    translate J h v (h • x) = v x :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective h) v x

theorem translate_projection (h : H) (a : MonoidAlgebra ℚ H) :
    cosetProjection J (MonoidAlgebra.of ℚ H h * a) = translate J h (cosetProjection J a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, map_add]
  | single x c =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      cosetProjection_single, cosetProjection_single, translate_single]
    rfl

/-- Augmentation of a finitely supported vector of coset coefficients. -/
def mass : ((H ⧸ J) →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => 1)

theorem mass_single (x : H ⧸ J) (a : ℚ) : mass J (Finsupp.single x a) = a := by
  rw [mass, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem mass_projection (a : MonoidAlgebra ℚ H) :
    mass J (cosetProjection J a) = augmentation a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single x c =>
    rw [cosetProjection_single, mass_single, augmentation, MonoidAlgebra.lift_single]
    exact (mul_one _).symm

theorem augmentation_boundary (v : G →₀ MonoidAlgebra ℚ H) :
    augmentation (freeBoundary (rho φ) v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single t a =>
    have e : augmentation (rho φ t) = 1 := by
      rw [rho, MonoidHom.comp_apply, augmentation, MonoidAlgebra.lift_of, MonoidHom.one_apply]
    rw [boundary_single, map_mul, map_sub, map_one, e, sub_self, mul_zero]

/-- The affine map into the permutation module. -/
def vertex (v : G →₀ MonoidAlgebra ℚ H) : (H ⧸ J) →₀ ℚ :=
  Finsupp.single ((1 : H) : H ⧸ J) 1 + cosetProjection J (freeBoundary (rho φ) v)

theorem mass_vertex (v : G →₀ MonoidAlgebra ℚ H) : mass J (vertex φ J v) = 1 := by
  rw [vertex, map_add, mass_single, mass_projection, augmentation_boundary, add_zero]

theorem vertex_support (v : G →₀ MonoidAlgebra ℚ H) : (vertex φ J v).support.Nonempty := by
  apply Finsupp.support_nonempty_iff.mpr
  intro hv
  have h := mass_vertex φ J v
  rw [hv, map_zero] at h
  exact zero_ne_one h

variable {φ} {z : G → G →₀ MonoidAlgebra ℚ H}

theorem vertex_equivariant (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) (g : G) (v : G →₀ MonoidAlgebra ℚ H) :
    let K := subgroup φ (labels z S)
    vertex φ K (rho φ g • v + D z S g) = translate K (φ g) (vertex φ K v) := by
  dsimp only [vertex]
  rw [map_add, map_add, D_boundary h S g, map_smul, smul_eq_mul, map_add, translate_single]
  rw [rho, MonoidHom.comp_apply, translate_projection, MulAction.Quotient.smul_coe,
    smul_eq_mul, mul_one]
  abel

/-- The affine stabilizer of v preserves its finite nonempty support
in the permutation module. -/
theorem stabilizes_support (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) (g : G) (v : G →₀ MonoidAlgebra ℚ H)
    (hv : rho φ g • v + D z S g = v) :
    let K := subgroup φ (labels z S)
    ∀ x, φ g • x ∈ (vertex φ K v).support ↔ x ∈ (vertex φ K v).support := by
  intro K x
  have e : vertex φ K v = translate K (φ g) (vertex φ K v) := by
    simpa only [hv] using vertex_equivariant h S g v
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  have he : vertex φ K v (φ g • x) = vertex φ K v x :=
    (congrArg (fun f : (H ⧸ K) →₀ ℚ => f (φ g • x)) e).trans (translate_apply K (φ g) _ x)
  rw [he]

end
end Quadrisecants.CutLabels
