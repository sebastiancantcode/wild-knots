import Quadrisecants.Clock
import Quadrisecants.ClockDisk
import Quadrisecants.ClockFiber
import Quadrisecants.DiskFactor

namespace Quadrisecants.Reclock

open Set Metric

/-- Collapse the constant intervals of a boundary parametrization while
preserving the open disk's image, injectivity and openness. -/
theorem light_disk {S : Type*} [MetricSpace S] {φ : ℂ → S}
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1))
    (ho : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W))
    (hn : (φ '' sphere 0 1).Nontrivial) :
    ∃ ψ : ℂ → S, ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (ball 0 1) ∧
      (∀ W ⊆ ball 0 1, IsOpen W → IsOpen (ψ '' W)) ∧
      ψ '' ball 0 1 = φ '' ball 0 1 ∧
      ∀ W : Set ℂ, IsOpen W → (W ∩ sphere 0 1).Nonempty →
        (ψ '' (W ∩ sphere 0 1)).Nontrivial := by
  have cf : Continuous (φ ∘ θ) := hc.comp_continuous continuous_θ
    (fun t => sphere_subset_closedBall (range_θ.subset (mem_range_self t)))
  have hne : ∃ a b, (φ ∘ θ) a ≠ (φ ∘ θ) b := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hn
    obtain ⟨a, rfl⟩ := range_θ.symm.subset hx
    obtain ⟨b, rfl⟩ := range_θ.symm.subset hy
    exact ⟨a, b, hxy⟩
  obtain ⟨c, hcc, hm, h0, h1, hf⟩ := clock (φ ∘ θ) cf hne
  obtain ⟨Q, cq, iq, qb, hmaps, hQ⟩ := clock_disk hcc hm h0 h1
  obtain ⟨qs, hfiber⟩ := clock_fiber (φ := φ) hcc hm h0 h1 hf hmaps hQ
  obtain ⟨ψ, cp, ip, op, pb, _, hψ⟩ := disk_factor hc hi ho cq iq qb qs hfiber
  exact ⟨ψ, cp, ip, op, pb, clock_light hcc hm h0 h1 hf hQ hψ⟩

end Quadrisecants.Reclock
