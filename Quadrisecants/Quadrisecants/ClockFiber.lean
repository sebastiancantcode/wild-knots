import Quadrisecants.ClockCircle
import Quadrisecants.ClockReduce

namespace Quadrisecants.Reclock

open Set Metric
open scoped unitInterval

variable {S : Type*} {φ ψ : ℂ → S} {c : I → I} {Q : ℂ → ℂ}

/-- The circle map induced by the clock is surjective and the original
boundary data agree across its fibers, including the fiber at the seam. -/
theorem clock_fiber (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) (h1 : c 1 = 1)
    (hf : ∀ s t, s ≤ t → (c s = c t ↔ ∀ u ∈ Icc s t, φ (θ u) = φ (θ s)))
    (hmaps : MapsTo Q (sphere 0 1) (sphere 0 1)) (hQ : ∀ t, Q (θ t) = θ (c t)) :
    Q '' sphere 0 1 = sphere 0 1 ∧
      ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, Q x = Q y → φ x = φ y := by
  have agree {s t : I} (he : c s = c t) : φ (θ s) = φ (θ t) := by
    rcases le_total s t with h | h
    · exact ((hf s t h).mp he _ (right_mem_Icc.mpr h)).symm
    · exact (hf t s h).mp he.symm _ (right_mem_Icc.mpr h)
  have seam {s t : I} (hs : c s = 0) (ht : c t = 1) : φ (θ s) = φ (θ t) := by
    rw [agree (hs.trans h0.symm), agree (ht.trans h1.symm), θ_zero, θ_one]
  refine ⟨Subset.antisymm hmaps.image_subset ?_, ?_⟩
  · intro z hz
    obtain ⟨t, rfl⟩ := range_θ.symm.subset hz
    obtain ⟨s, rfl⟩ := surjective_of_clock hc hm h0 h1 t
    exact ⟨θ s, range_θ.subset (mem_range_self s), hQ s⟩
  · intro x hx y hy he
    obtain ⟨s, rfl⟩ := range_θ.symm.subset hx
    obtain ⟨t, rfl⟩ := range_θ.symm.subset hy
    rw [hQ, hQ, θ_eq_iff] at he
    rcases he with h | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact agree h
    · exact seam hs ht
    · exact (seam ht hs).symm

/-- Every relatively open nonempty part of the circle has more than
one image point under the factored map. -/
theorem clock_light (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) (h1 : c 1 = 1)
    (hf : ∀ s t, s ≤ t → (c s = c t ↔ ∀ u ∈ Icc s t, φ (θ u) = φ (θ s)))
    (hQ : ∀ t, Q (θ t) = θ (c t)) (hψ : ∀ x ∈ closedBall (0 : ℂ) 1, ψ (Q x) = φ x) :
    ∀ W : Set ℂ, IsOpen W → (W ∩ sphere 0 1).Nonempty →
      (ψ '' (W ∩ sphere 0 1)).Nontrivial := by
  have ht (t : I) : θ t ∈ sphere (0 : ℂ) 1 := range_θ.subset (mem_range_self t)
  have hg (t : I) : ψ (θ (c t)) = φ (θ t) := by
    rw [← hQ]
    exact hψ _ (sphere_subset_closedBall (ht t))
  rintro W ho ⟨x, hx, hs⟩
  obtain ⟨t, rfl⟩ := range_θ.symm.subset hs
  obtain ⟨a, ha, b, hb, hne⟩ := no_open_collapse (f := φ ∘ θ) (g := ψ ∘ θ)
    hc hm h0 h1 hf hg (θ ⁻¹' W) (ho.preimage continuous_θ) ⟨t, hx⟩
  exact ⟨_, ⟨θ a, ⟨ha, ht a⟩, rfl⟩, _, ⟨θ b, ⟨hb, ht b⟩, rfl⟩, hne⟩

end Quadrisecants.Reclock
