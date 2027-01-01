import Quadrisecants.EndCollarSlice
import Quadrisecants.PuncturedFreeBase

/-!
# The sphere minus at most two specified centers

Stereographic coordinates reduce the two-center case to the punctured
complex plane. Repeating the first center gives the one-center case.
-/

namespace Quadrisecants.EndCollar
open Set
open scoped ContinuousMap
noncomputable section

variable {S : Type*} [TopologicalSpace S]

private def twice {z w : S} (ne : w ≠ z) (e : ↥({z}ᶜ : Set S) ≃ₜ ℂ) :
    ↥({z,w}ᶜ : Set S) ≃ₜ ↥(univ \ {e ⟨w,ne⟩}) := by
  let a : C(↥({z,w}ᶜ : Set S),↥({z}ᶜ : Set S)) :=
    ContinuousMap.inclusion (fun _ hx he => hx (Or.inl he))
  let b : C(↥(univ \ {e ⟨w,ne⟩}),ℂ) := ContinuousMap.subtypeVal _
  exact {
    toFun x := ⟨e (a x),mem_univ _,fun he =>
      x.property (Or.inr (congrArg Subtype.val (e.injective he)))⟩
    invFun y := ⟨(e.symm (b y)).val,fun h => h.elim (e.symm (b y)).property
      (fun k => y.property.2 ((e.apply_symm_apply (b y)).symm.trans
        (congrArg e (Subtype.ext k))))⟩
    left_inv x := Subtype.ext (congrArg (Subtype.val : ↥({z}ᶜ : Set S) → S)
      (e.symm_apply_apply (a x)))
    right_inv y := Subtype.ext (e.apply_symm_apply (b y))
    continuous_toFun := (e.continuous.comp a.continuous).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp b.continuous).subtype_val.subtype_mk _ }

theorem abelian_punctures (chart : ∀ z : S, Nonempty (↥({z}ᶜ : Set S) ≃ₜ ℂ)) (z w : S) :
    AbelianLoops ↥({z,w}ᶜ : Set S) := by
  obtain ⟨e⟩ := chart z
  by_cases same : w = z
  · subst w
    rw [Set.insert_eq_of_mem (mem_singleton _)]
    exact (disk (P := ℂ)).of_equiv e.toHomotopyEquiv
  obtain ⟨p⟩ := PuncturedFree.punctured isOpen_univ convex_univ (mem_univ (e ⟨w,same⟩))
  let E := (twice same e).toHomotopyEquiv.trans p
  exact circle.of_equiv (E.trans
    (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm.toHomotopyEquiv)

end
end Quadrisecants.EndCollar
