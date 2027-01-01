import Quadrisecants.Matching

namespace Quadrisecants.Separator

open Set

variable {E X : Type*} {h : ℝ → E} {k : ℝ → X} {T A B : Set ℝ}

/-- At a contact, the visits in the two ordered pieces exhaust the fiber.
In particular, its first visit is unique. -/
theorem contact_injective
    (hk : ∀ u ∈ T, ∀ v ∈ T, h u = h v ↔ k u = k v)
    (htwo : ∀ w, {t ∈ T | h t = w}.encard ≤ 2)
    (ha : A ⊆ T) (hb : B ⊆ T) (hab : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    InjOn k (A ∩ k ⁻¹' (k '' A ∩ k '' B)) := by
  intro a h₁ a' h₂ he
  obtain ⟨b, h₃, heq⟩ := h₁.2.2
  have hp : (a,b) ∈ Matching.pairs h T :=
    ⟨⟨ha h₁.1, hb h₃⟩, hab _ h₁.1 _ h₃, (hk _ (ha h₁.1) _ (hb h₃)).mpr heq.symm⟩
  have hq : (a',b) ∈ Matching.pairs h T :=
    ⟨⟨ha h₂.1, hb h₃⟩, hab _ h₂.1 _ h₃, (hk _ (ha h₂.1) _ (hb h₃)).mpr (heq.trans he).symm⟩
  exact congrArg Prod.fst (Matching.unique_pair htwo hp hq ((hk _ (ha h₁.1) _ (ha h₂.1)).mpr he))

/-- A connected image meeting a closed set and its exterior has a
contact approachable from the exterior. -/
theorem contact_exterior [TopologicalSpace X] {D Q : Set X}
    (hd : IsClosed D) (hp : IsPreconnected (k '' A)) (he : k '' A ∩ D = Q)
    (hq : Q.Nonempty) (hout : ∃ x ∈ k '' A, x ∉ D) :
    ∃ z ∈ Q, z ∈ closure Dᶜ := by
  obtain ⟨x, hx, hx'⟩ := hout
  have hcover : k '' A ⊆ D ∪ closure Dᶜ :=
    fun z _ => or_iff_not_imp_left.mpr fun hz => subset_closure hz
  obtain ⟨z, hz, hzD, hz'⟩ := isPreconnected_closed_iff.mp hp D (closure Dᶜ)
    hd isClosed_closure hcover (he.symm ▸ hq) ⟨x, hx, subset_closure hx'⟩
  exact ⟨z, he ▸ (show z ∈ k '' A ∩ D from ⟨hz, hzD⟩), hz'⟩

end Quadrisecants.Separator
