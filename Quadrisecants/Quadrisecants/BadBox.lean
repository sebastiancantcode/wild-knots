import Quadrisecants.Frame

/-! Failure of the boundary lift condition gives an ordered rectangle
whose four edges avoid coincidences. -/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S]

def BadBox (k : ℝ → S) (T : Set ℝ) : Prop :=
  ∃ o : S, ∀ σ : S → ℂ, Plane o σ →
    ∃ a b u v : ℝ, a < b ∧ b < u ∧ u < v ∧ Icc a b ⊆ T ∧ Icc u v ⊆ T ∧
      o ∉ k '' Icc a b ∪ k '' Icc u v ∧
      (∀ s ∈ Icc a b, k s ≠ k u ∧ k s ≠ k v) ∧
      (∀ t ∈ Icc u v, k a ≠ k t ∧ k b ≠ k t) ∧
      ¬ BoundaryLift (phase σ (σ ∘ k) ∘ k) a b u v

theorem bad_of_not_zero {k : ℝ → S} {T : Set ℝ} (hz : ¬ Zero k T) : BadBox k T := by
  by_contra h
  apply hz
  intro o
  by_contra hσ
  apply h
  refine ⟨o, ?_⟩
  intro σ hp
  by_contra hbox
  apply hσ
  refine ⟨σ, hp, ?_⟩
  intro a b u v _ hbu huv hab huvT ho x hx y hy hxy hs ht
  by_contra hbad
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  refine hbox ⟨x, y, u, v, hxy, hy.2.trans_lt hbu, huv, sub.trans hab, huvT, ?_, hs, ht, hbad⟩
  exact fun hmem => ho (hmem.imp (fun hm => image_mono sub hm) id)

theorem plane_exists (w : S) (h : Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ)) :
    ∃ σ : S → ℂ, Plane w σ := by
  classical
  obtain ⟨e⟩ := h
  refine ⟨fun z => if hz : z ≠ w then e ⟨z, hz⟩ else 0, e, ?_⟩
  intro z hz
  exact dite_eq_left hz

end Quadrisecants.Face
