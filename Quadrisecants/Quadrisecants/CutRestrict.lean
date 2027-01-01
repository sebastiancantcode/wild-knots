import Quadrisecants.CutLabelsStabilizer
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Restricting a crossed lift to the image group

Erase coefficients outside the image subgroup. This projection respects
left multiplication by group elements in the image, which preserves the
crossed identity. It also respects right multiplication by these elements,
which preserves all left multiples of the presentation relations.
-/

namespace Quadrisecants.CutLabels
open Projective
noncomputable section

variable {G P : Type*} [Group G] [Group P]

section Coefficients
open MonoidAlgebra

/-- The coefficient projection to a subgroup ring. -/
def trim (H : Subgroup P) : MonoidAlgebra ℚ P →+ MonoidAlgebra ℚ H :=
  comapDomainAddMonoidHom H.subtype H.subtype_injective

variable (H : Subgroup P)

theorem trim_coeff (a : MonoidAlgebra ℚ P) (h : H) :
    (trim H a).coeff h = a.coeff (h : P) := rfl

theorem trim_one : trim H 1 = 1 := by
  rw [one_def, one_def]
  exact comapDomain_single_map H.subtype H.subtype_injective (1 : H) 1

theorem trim_left (h : H) (a : MonoidAlgebra ℚ P) :
    trim H (of ℚ P h * a) = of ℚ H h * trim H a := by
  ext x
  rw [trim_coeff, of_apply, of_apply, coeff_single_mul_apply, coeff_single_mul_apply, trim_coeff]
  rfl

theorem trim_right (h : H) (a : MonoidAlgebra ℚ P) :
    trim H (a * of ℚ P h) = trim H a * of ℚ H h := by
  ext x
  rw [trim_coeff, of_apply, of_apply, coeff_mul_single_apply, coeff_mul_single_apply, trim_coeff]
  rfl

theorem trim_inclusion (a : MonoidAlgebra ℚ H) :
    trim H (mapDomainRingHom ℚ H.subtype a) = a := by
  ext x
  rw [trim_coeff]
  exact Finsupp.mapDomain_apply_of_injective H.subtype_injective a.coeff x

end Coefficients

variable (φ : G →* P)

/-- Project every coefficient of the free module, retaining its original label. -/
def restrictCoords : (G →₀ MonoidAlgebra ℚ P) →+ (G →₀ MonoidAlgebra ℚ φ.range) :=
  Finsupp.mapRange.addMonoidHom (trim φ.range)

theorem restrict_apply (v : G →₀ MonoidAlgebra ℚ P) (g : G) :
    restrictCoords φ v g = trim φ.range (v g) := rfl

theorem restrict_single (g : G) (a : MonoidAlgebra ℚ P) :
    restrictCoords φ (Finsupp.single g a) = Finsupp.single g (trim φ.range a) :=
  Finsupp.mapRange_single (hf := map_zero (trim φ.range))

theorem restrict_smul (g : G) (v : G →₀ MonoidAlgebra ℚ P) :
    restrictCoords φ (rho φ g • v) = rho φ.rangeRestrict g • restrictCoords φ v := by
  apply Finsupp.ext
  intro i
  rw [restrict_apply, Finsupp.smul_apply, Finsupp.smul_apply, restrict_apply]
  exact trim_left φ.range (φ.rangeRestrict g) _

/-- Extend a vector back to the ambient group ring by zero. -/
def incl : (G →₀ MonoidAlgebra ℚ φ.range) →+ (G →₀ MonoidAlgebra ℚ P) :=
  Finsupp.mapRange.addMonoidHom (MonoidAlgebra.mapDomainRingHom ℚ φ.range.subtype).toAddMonoidHom

theorem incl_apply (v : G →₀ MonoidAlgebra ℚ φ.range) (g : G) :
    incl φ v g = MonoidAlgebra.mapDomainRingHom ℚ φ.range.subtype (v g) := rfl

theorem restrict_incl (v : G →₀ MonoidAlgebra ℚ φ.range) : restrictCoords φ (incl φ v) = v :=
  Finsupp.ext fun i => trim_inclusion φ.range (v i)

theorem incl_injective : Function.Injective (incl φ) :=
  Function.LeftInverse.injective (restrict_incl φ)

theorem incl_smul (g : G) (v : G →₀ MonoidAlgebra ℚ φ.range) :
    incl φ (rho φ.rangeRestrict g • v) = rho φ g • incl φ v := by
  apply Finsupp.ext
  intro i
  rw [incl_apply, Finsupp.smul_apply, Finsupp.smul_apply, incl_apply, smul_eq_mul,
    smul_eq_mul, map_mul]
  have e : MonoidAlgebra.mapDomainRingHom ℚ φ.range.subtype (rho φ.rangeRestrict g) =
      rho φ g := MonoidAlgebra.mapDomain_single
  rw [e]

/-- The coefficient multiplying the relation may be arbitrary in the
ambient group ring. The only right multiplier is the image of the first
member of the pair defining the relation. -/
theorem restrict_relation (a : MonoidAlgebra ℚ P) (p : G × G) :
    restrictCoords φ (a • relation (rho φ) p) =
      trim φ.range a • relation (rho φ.rangeRestrict) p := by
  have e : trim φ.range (a * rho φ p.1) = trim φ.range a * rho φ.rangeRestrict p.1 :=
    trim_right φ.range (φ.rangeRestrict p.1) a
  simp only [relation, smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
    map_sub, map_add, restrict_single, e]

theorem restrict_relations {v : G →₀ MonoidAlgebra ℚ P} (hv : v ∈ relations (rho φ)) :
    restrictCoords φ v ∈ relations (rho φ.rangeRestrict) := by
  have all (a : MonoidAlgebra ℚ P) :
      restrictCoords φ (a • v) ∈ relations (rho φ.rangeRestrict) := by
    unfold relations at hv
    induction hv using Submodule.span_induction generalizing a with
    | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      rw [restrict_relation]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    | zero => rw [smul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [smul_add, map_add]
      exact Submodule.add_mem _ (hx a) (hy a)
    | smul b x _ hx =>
      rw [← mul_smul]
      exact hx (a * b)
  simpa only [one_smul] using all 1

/-- The free lift over the image group. -/
def zH (z : G → G →₀ MonoidAlgebra ℚ P) (g : G) := restrictCoords φ (z g)

variable {φ} {z : G → G →₀ MonoidAlgebra ℚ P}

theorem zH_crossed (hz : Crossed (rho φ) z) : Crossed (rho φ.rangeRestrict) (zH φ z) := by
  intro g h
  rw [zH, hz, map_add, restrict_smul]
  rfl

theorem zH_mkQ (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g) (g : G) :
    (relations (rho φ.rangeRestrict)).mkQ (zH φ z g) = d (rho φ.rangeRestrict) g := by
  have hv : z g - Finsupp.single g 1 ∈ relations (rho φ) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h g, d, sub_self]
  have he := restrict_relations φ hv
  rw [map_sub, restrict_single, trim_one] at he
  rw [← sub_eq_zero, d, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact he

/-- Both conditions on a free lift pass to the image. -/
theorem restrict_lift (hz : Crossed (rho φ) z)
    (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g) :
    Crossed (rho φ.rangeRestrict) (zH φ z) ∧
      ∀ g, (relations (rho φ.rangeRestrict)).mkQ (zH φ z g) = d (rho φ.rangeRestrict) g :=
  ⟨zH_crossed hz, zH_mkQ h⟩

/-- Apply the vertex argument with the retraction defined on the image
group alone. The fixing condition uses the restricted coordinates. -/
theorem range_vertex_fg (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) (v : G →₀ MonoidAlgebra ℚ φ.range) (W : Subgroup φ.range)
    (fixes : ∀ w : W, ∃ g, φ.rangeRestrict g = w ∧
      rho φ.rangeRestrict g • v + D (zH φ z) S g = v)
    (r : φ.range →* W) (hr : ∀ w : W, r w = w) : W.FG :=
  vertex_fg (zH_mkQ h) S v W fixes r hr

end
end Quadrisecants.CutLabels
