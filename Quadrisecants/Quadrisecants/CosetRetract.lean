import Quadrisecants.Support
import Mathlib.GroupTheory.Complement

/-!
# Retraction by summing over right coset representatives

Write every group element uniquely as `h * x` with `h ∈ H` and `x` a
representative of a right coset. Choosing 1 for the coset H makes the
resulting left k[H]-linear map a retraction, without a normality assumption.
-/

noncomputable section
namespace Quadrisecants.CosetRetract

open MonoidAlgebra Rank

variable {G : Type*} [Group G] (H : Subgroup G)

/-- A right transversal through 1. -/
def reps : Set G := (H.exists_isComplement_right 1).choose

theorem reps_complement : Subgroup.IsComplement (H : Set G) (reps H) :=
  (H.exists_isComplement_right 1).choose_spec.1

theorem one_mem_reps : 1 ∈ reps H :=
  (H.exists_isComplement_right 1).choose_spec.2

/-- The left coefficient in the right coset decomposition. -/
def residue (g : G) : H := ((reps_complement H).equiv g).1

theorem residue_mul (h : H) (g : G) :
    residue H ((h : G) * g) = h * residue H g := by
  unfold residue
  rw [(reps_complement H).equiv_mul_left h g]

theorem residue_mul_rep (h : H) {x : G} (hx : x ∈ reps H) :
    residue H ((h : G) * x) = h := by
  have he : residue H x = 1 :=
    (reps_complement H).equiv_fst_eq_one_of_mem_of_one_mem H.one_mem hx
  rw [residue_mul, he, mul_one]

@[simp] theorem residue_subtype (h : H) : residue H (h : G) = h := by
  simpa only [mul_one] using residue_mul_rep H h (one_mem_reps H)

variable {k : Type*} [CommRing k]

/-- Sum the left coefficients over the chosen right cosets. -/
def r : MonoidAlgebra k G →+ MonoidAlgebra k H where
  toFun := mapDomain (residue H)
  map_zero' := mapDomain_zero _
  map_add' := mapDomain_add _

@[simp] theorem r_single (g : G) (a : k) :
    r H (single g a) = single (residue H g) a :=
  mapDomain_single

theorem r_single_mul_rep (h : H) {x : G} (hx : x ∈ reps H) (a : k) :
    r H (single ((h : G) * x) a) = single h a := by
  rw [r_single, residue_mul_rep H h hx]

@[simp] theorem augmentation_r (x : MonoidAlgebra k G) :
    augmentation (r H x) = augmentation x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single g a =>
    rw [r_single, augmentation, augmentation, lift_single, lift_single]
    rfl

theorem inclusion_single (h : H) (a : k) :
    mapDomainRingHom k H.subtype (single h a) = single (h : G) a :=
  mapDomain_single

@[simp] theorem r_inclusion (x : MonoidAlgebra k H) :
    r H (mapDomainRingHom k H.subtype x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single h a => rw [inclusion_single, r_single, residue_subtype]

/-- The retraction commutes with left multiplication by subgroup coefficients. -/
theorem r_inclusion_mul (x : MonoidAlgebra k H) (y : MonoidAlgebra k G) :
    r H (mapDomainRingHom k H.subtype x * y) = x * r H y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [map_add, add_mul, map_add, hx, hz, add_mul]
  | single h a =>
    rw [inclusion_single]
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | single g b => rw [single_mul_single, r_single, residue_mul, r_single, single_mul_single]

/-- On entries already supported in H, retraction followed by inclusion is the identity. -/
theorem inclusion_r (x : MonoidAlgebra k G) (hx : ∀ g ∈ x.coeff.support, g ∈ H) :
    mapDomainRingHom k H.subtype (r H x) = x := by
  conv_lhs => rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← sum_coeff_single x, Finsupp.sum]
  refine Finset.sum_congr rfl ?_
  intro g hg
  rw [r_single, inclusion_single, residue_subtype H ⟨g, hx g hg⟩]

theorem coeff_r_of_supported (x : MonoidAlgebra k G)
    (hx : ∀ g ∈ x.coeff.support, g ∈ H) (h : H) :
    (r H x).coeff h = x.coeff h := by
  conv_rhs => rw [← inclusion_r H x hx]
  exact (Finsupp.mapDomain_apply_of_injective H.subtype_injective (r H x).coeff h).symm

theorem r_mul_of_supported (x y : MonoidAlgebra k G)
    (hx : ∀ g ∈ x.coeff.support, g ∈ H) :
    r H (x * y) = r H x * r H y := by
  rw [← r_inclusion_mul, inclusion_r H x hx]

end Quadrisecants.CosetRetract
