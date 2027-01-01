import Quadrisecants.Projective
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# The universal crossed module with trivial action

For a commutative coefficient ring k the module for the constant action
is the first homology module in its elementary form k ⊗[ℤ] Gᵃᵇ.
We identify the generators in both directions.
-/

namespace Quadrisecants.TrivialAction

noncomputable section

open Quadrisecants.Projective
open scoped TensorProduct

variable (k G : Type*) [CommRing k] [Group G]

/-- With trivial action the crossed identity is the ordinary additive law. -/
def dHom : G →* Multiplicative (PG (1 : G →* k)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (d (1 : G →* k) g)) (by
    intro g h
    rw [crossed_d, MonoidHom.one_apply, one_smul, ofAdd_add])

/-- The generator map descends through the abelianization. -/
def abelianD : Additive (Group.Abelianization G) →ₗ[ℤ] PG (1 : G →* k) :=
  (MonoidHom.toAdditiveLeft (Group.Abelianization.lift (dHom k G))).toIntLinearMap

@[simp] theorem abelianD_of (g : G) :
    abelianD k G (Additive.ofMul (Group.Abelianization.of g)) = d (1 : G →* k) g := rfl

/-- Send the universal generator to the corresponding simple tensor. -/
def toTensor : PG (1 : G →* k) →ₗ[k] k ⊗[ℤ] Additive (Group.Abelianization G) :=
  desc (fun g => (1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) (by
    intro g h
    simp only [MonoidHom.one_apply, one_smul, map_mul, ofMul_mul, TensorProduct.tmul_add])

@[simp] theorem toTensor_d (g : G) :
    toTensor k G (d (1 : G →* k) g) =
      (1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g) := by
  erw [toTensor, desc_d]

/-- Extend the abelianized generator map by scalars. -/
def fromTensor : k ⊗[ℤ] Additive (Group.Abelianization G) →ₗ[k] PG (1 : G →* k) :=
  (abelianD k G).liftBaseChange k

@[simp] theorem fromTensor_one_of (g : G) :
    fromTensor k G ((1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) =
      d (1 : G →* k) g := by
  rw [fromTensor, LinearMap.liftBaseChange_one_tmul, abelianD_of]

theorem from_to : (fromTensor k G).comp (toTensor k G) = LinearMap.id := by
  apply Projective.hom_ext
  intro g
  rw [LinearMap.comp_apply, toTensor_d, fromTensor_one_of, LinearMap.id_apply]

theorem to_from : (toTensor k G).comp (fromTensor k G) = LinearMap.id := by
  apply (LinearMap.liftBaseChangeEquiv (R := ℤ) k).symm.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of G y
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply,
    LinearMap.comp_apply, fromTensor_one_of, toTensor_d, LinearMap.id_apply]

/-- Canonical identification of the trivial-action presentation with
the extension of scalars of the abelianization. -/
def homologyEquiv :
    PG (1 : G →* k) ≃ₗ[k] k ⊗[ℤ] Additive (Group.Abelianization G) :=
  LinearEquiv.ofLinearMap (toTensor k G) (fromTensor k G) (to_from k G) (from_to k G)

@[simp] theorem homologyEquiv_d (g : G) :
    homologyEquiv k G (d (1 : G →* k) g) =
      (1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g) :=
  toTensor_d k G g

@[simp] theorem homologyEquiv_symm_of (g : G) :
    (homologyEquiv k G).symm ((1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) =
      d (1 : G →* k) g :=
  fromTensor_one_of k G g

/-- In this identification the augmented crossed form takes the class
of g to the augmentation of its value on g. -/
theorem augmentedForm_on_generator {R : Type*} [Ring R] {ρ : G →* R}
    (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1) {f : G → R} (hf : Crossed ρ f) (g : G) :
    augmentedForm ε hε hf
      ((homologyEquiv k G).symm ((1 : k) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g))) =
      ε (f g) := by
  rw [homologyEquiv_symm_of, augmentedForm, desc_d]

end

end Quadrisecants.TrivialAction
