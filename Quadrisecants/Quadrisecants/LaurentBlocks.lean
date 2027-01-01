import Quadrisecants.LaurentMatrix
import Quadrisecants.SupportDrop

/-!
# From rows to the local injectivity test

The stacked matrix is indexed by a finite collection of input heights
and all output heights. The output index can remain infinite throughout.
This module identifies the statement for rows with the finite detection
hypothesis used in the local image argument.
-/

namespace Quadrisecants.LaurentBlocks

noncomputable section

open Quadrisecants.LaurentMatrix Quadrisecants.SupportDrop
open Quadrisecants.Rank Quadrisecants.LocalImage

universe u v

variable {k R : Type*} [Field k] [Ring R]
variable {I : Type u} {J : Type v}

/-- The scalar kernel condition as ordinary finite sums. -/
theorem augmented_kernel_iff [Fintype I] (ε : R →+* k) (A : I → J → R) :
    (equations ε A).ker = ⊥ ↔
      ∀ x : I → k, (∀ j, ∑ i, x i * ε (A i j) = 0) → x = 0 := by
  refine ⟨augmented_zero ε A, ?_⟩
  intro h
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  have he : (fun p => v p) = 0 := by
    apply h
    intro j
    have hz := congrFun (LinearMap.mem_ker.mp hv) j
    rw [equations_apply, Finsupp.sum_fintype _ _ (fun p => zero_mul _)] at hz
    exact hz
  exact Finsupp.ext fun p => congrFun he p

/-- The output need not have a support cutoff. -/
theorem blocks_kernel {G : Type*} [Group G] [Fintype I]
    {π : G →* Multiplicative ℤ} {S : Finset G}
    (r : Reps π S) (D : Finset (Multiplicative ℤ))
    (A : I → J → MonoidAlgebra k G)
    (hA : (equations (augmentation (k := k) (P := G)).toRingHom A).ker = ⊥) :
    (equations (augmentation (k := k) (P := π.ker)).toRingHom
      (r.blocks D A)).ker = ⊥ := by
  rw [augmented_kernel_iff]
  exact r.blocks_detect D A (augmented_zero _ _ hA)

/-- Matrix injectivity on arbitrary output families supplies precisely the
hypothesis required by the local image proof. -/
theorem detects_of_rows (ε : R →+* k)
    (hr : ∀ {I : Type u} {J : Type v} [Fintype I] (A : I → J → R),
      (∀ w : I → k, (∀ j, ∑ i, w i * ε (A i j) = 0) → w = 0) →
      ∀ x : I → R, (∀ j, ∑ i, x i * A i j = 0) → x = 0) :
    DetectsInjectivity.{u,v} ε := by
  intro A B _ _ U hU x hx
  have he := hr (entries U) (augmented_zero _ _ hU) x
    (fun j => (forms_apply U x j).symm.trans (hx j))
  exact Finsupp.ext fun p => congrFun he p

/-- Conversely, the finite test controls matrices with infinitely many
columns, since the augmented rows are a finite-dimensional space. -/
theorem rows_of_detects {ε : R →+* k} (hε : DetectsInjectivity.{u,v} ε)
    [Fintype I] (A : I → J → R)
    (hA : ∀ w : I → k, (∀ j, ∑ i, w i * ε (A i j) = 0) → w = 0)
    (x : I → R) (hx : ∀ j, ∑ i, x i * A i j = 0) : x = 0 := by
  let U := fun j : J => Finsupp.linearCombination R (fun i => A i j)
  have he : entries U = A := by
    funext i j
    rw [entries]
    change Finsupp.linearCombination R _ (Finsupp.single i 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hU : (equations ε (entries U)).ker = ⊥ := by
    rw [he, augmented_kernel_iff]
    exact hA
  let v := Finsupp.equivFunOnFinite.symm x
  have hv : v = 0 := by
    apply zero_of_augmented_injective hε U hU
    intro j
    rw [forms_apply, he]
    exact hx j
  exact funext fun i => DFunLike.congr_fun hv i

end

end Quadrisecants.LaurentBlocks
