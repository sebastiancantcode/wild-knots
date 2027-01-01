import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-! Passing to the unit sphere preserves coincidences on the parameter set. -/

namespace Quadrisecants.Separator

open Set

theorem lift_sphere {E : Type*} [NormedAddCommGroup E] [Nontrivial E] [NormedSpace ℝ E]
    (h : ℝ → E) (T : Set ℝ) (hn : ∀ t ∈ T, ‖h t‖ = 1) (hc : ContinuousOn h T) :
    ∃ k : ℝ → Metric.sphere (0 : E) 1, ContinuousOn k T ∧
      (∀ t ∈ T, (k t : E) = h t) ∧
      (∀ u ∈ T, ∀ v ∈ T, h u = h v ↔ k u = k v) := by
  classical
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr zero_le_one
  let k : ℝ → Metric.sphere (0 : E) 1 := fun t =>
    if ht : t ∈ T then ⟨h t, by simp [hn t ht]⟩ else ⟨p, hp⟩
  have he (t : ℝ) (ht : t ∈ T) : (k t : E) = h t := by simp [k, ht]
  refine ⟨k, ?_, he, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr (hc.congr he)
  · intro u hu v hv
    rw [← he u hu, ← he v hv]
    exact Subtype.val_injective.eq_iff

/-- The first parameter cannot be the unique representative of an interior contact. -/
theorem outside_contacts {X : Type*} (k : ℝ → X) {A : Set ℝ} {Q : Set X}
    (ha : IsCompact A) (hne : A.Nonempty) (hq : Q ⊆ k '' interior A)
    (hi : InjOn k (A ∩ k ⁻¹' Q)) : ∃ z ∈ k '' A, z ∉ Q := by
  obtain ⟨x, hx⟩ := ha.exists_isLeast hne
  refine ⟨k x, ⟨x, hx.1, rfl⟩, ?_⟩
  intro h
  obtain ⟨y, hy, he⟩ := hq h
  have hyq : k y ∈ Q := he.symm ▸ h
  have hyx := hi ⟨interior_subset hy, hyq⟩ ⟨hx.1, h⟩ he
  have hgt := interior_mono (show A ⊆ Ici x from hx.2) hy
  rw [interior_Ici] at hgt
  exact (show x < y from hgt).ne hyx.symm

theorem visit_outside_contacts {X : Type*} (k : ℝ → X) {A B : Set ℝ}
    (ha : IsCompact A) (hne : A.Nonempty)
    (hq : k '' A ∩ k '' B ⊆ k '' interior A ∩ k '' interior B)
    (hi : InjOn k (A ∩ k ⁻¹' (k '' A ∩ k '' B))) :
    ∃ z ∈ k '' A, z ∉ k '' A ∩ k '' B :=
  outside_contacts k ha hne (hq.trans inter_subset_left) hi

end Quadrisecants.Separator
