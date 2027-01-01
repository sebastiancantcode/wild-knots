import Quadrisecants.Reindex
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

namespace Quadrisecants.Double

open Set

/-- Restrict an ambient equivalence fixing the omitted point to the planar chart. -/
theorem arc_theorem {X : Type*} [TopologicalSpace X] [T2Space X] {o : X}
    (e : ({o}ᶜ : Set X) ≃ₜ ℂ)
    (hequiv : ∀ a b : unitInterval → X,
      Continuous a → Function.Injective a → o ∉ range a →
      Continuous b → Function.Injective b → o ∉ range b →
      ∃ H : X ≃ₜ X, H o = o ∧ H '' range a = range b) :
    Slit.ArcTheorem := by
  intro f hc hi
  let σ : ℂ → X := Subtype.val ∘ e.symm
  have cs : Continuous σ := continuous_subtype_val.comp e.symm.continuous
  have js : Function.Injective σ := Subtype.val_injective.comp e.symm.injective
  have miss (z : ℂ) : σ z ≠ o := (e.symm z).property
  let τ := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  let a := σ ∘ (Icc (-1 : ℝ) 1).domRestrict f ∘ τ
  let b := σ ∘ unitInterval.domRestrict Complex.ofReal
  have ca : Continuous a := cs.comp (hc.domRestrict.comp τ.continuous)
  have ja : Function.Injective a := by
    intro x y h
    exact τ.injective (Subtype.ext (hi (τ x).property (τ y).property (js h)))
  have cb : Continuous b := cs.comp (Complex.continuous_ofReal.comp continuous_subtype_val)
  have jb : Function.Injective b := by
    intro x y h
    exact Subtype.ext (Complex.ofReal_injective (js h))
  obtain ⟨H, ho, hH⟩ := hequiv a b ca ja (fun ⟨_, h⟩ => miss _ h)
    cb jb (fun ⟨_, h⟩ => miss _ h)
  let K : ({o}ᶜ : Set X) ≃ₜ ({o}ᶜ : Set X) := H.sets (by
    ext x
    change x ≠ o ↔ H x ≠ o
    rw [← ho, H.injective.ne_iff, ho])
  let G := (e.symm.trans K).trans e
  have comm : σ ∘ G = H ∘ σ := by
    funext z
    change (e.symm (e (K (e.symm z)))).val = H (σ z)
    rw [e.symm_apply_apply]
    rfl
  refine ⟨G, image_injective.mpr js ?_⟩
  rw [← image_comp, comm, image_comp]
  unfold a b at hH
  rw [range_comp, τ.surjective.range_comp, range_domRestrict, range_comp,
    range_domRestrict] at hH
  exact hH

end Quadrisecants.Double
