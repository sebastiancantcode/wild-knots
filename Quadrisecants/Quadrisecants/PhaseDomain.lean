import Quadrisecants.Universal
import Quadrisecants.ArgumentChange

/-! The angular phase on subsets of a crossing rectangle free of coincidences. -/

namespace Quadrisecants.Face

open Set Angular NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ}

theorem Crossing.phase_on (c : Crossing γ B) {S : Set (ℝ × ℝ)}
    (hs : S ⊆ Icc c.a c.b ×ˢ Icc c.u c.v)
    (hd : ∀ z ∈ S, z ∉ zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)) :
    let P := phase c.σ (c.σ ∘ c.k) ∘ c.k
    ContinuousOn (Function.uncurry P) S ∧ ∀ z ∈ S, ‖P z.1 z.2‖ = 1 := by
  let d (z : ℝ × ℝ) := c.σ (c.k z.1) - c.σ (c.k z.2)
  have cs := c.plane.cont c.off
  have ca : ContinuousOn (c.σ ∘ c.k) (Icc c.a c.b) :=
    cs.comp (c.ck.mono c.left) fun x hx ↦ .inl ⟨x, hx, rfl⟩
  have cu : ContinuousOn (c.σ ∘ c.k) (Icc c.u c.v) :=
    cs.comp (c.ck.mono c.right) fun y hy ↦ .inr ⟨y, hy, rfl⟩
  have cd : ContinuousOn d S :=
    (ca.comp continuous_fst.continuousOn (fun _ hz ↦ (hs hz).1)).sub
      (cu.comp continuous_snd.continuousOn (fun _ hz ↦ (hs hz).2))
  have nd (z) (hz : z ∈ S) : d z ≠ 0 := by
    intro e
    apply hd z hz
    rw [← c.data.chart_eq]
    exact ⟨hs hz, sub_eq_zero.mpr (sub_eq_zero.mp e).symm⟩
  exact ⟨(cd.norm.inv₀ fun z hz ↦ norm_ne_zero_iff.mpr (nd z hz)).smul cd,
    fun z hz ↦ norm_normalize (nd z hz)⟩

private theorem vertical_edge (P : ℝ → ℝ → ℂ) (x u v : ℝ)
    (hp : ContinuousOn (Function.uncurry P) ({x} ×ˢ Icc u v) ∧
      ∀ z ∈ ({x} : Set ℝ) ×ˢ Icc u v, ‖P z.1 z.2‖ = 1) : Edge (P x) u v := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (x,t)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  have hf : MapsTo f (Icc u v) ({x} ×ˢ Icc u v) := fun _ ht ↦ ⟨rfl, ht⟩
  exact ⟨hp.1.comp cf.continuousOn hf, fun t ht ↦ hp.2 (f t) (hf ht)⟩

theorem Crossing.vertical (c : Crossing γ B) {x : ℝ} (hx : x ∈ Icc c.a c.b)
    (hn : x ∉ Prod.fst '' (zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v))) :
    Edge ((phase c.σ (c.σ ∘ c.k) ∘ c.k) x) c.u c.v := by
  have hs : ({x} : Set ℝ) ×ˢ Icc c.u c.v ⊆ Icc c.a c.b ×ˢ Icc c.u c.v :=
    prod_mono (singleton_subset_iff.mpr hx) (Subset.refl _)
  exact vertical_edge (phase c.σ (c.σ ∘ c.k) ∘ c.k) x c.u c.v
    (c.phase_on hs (fun z hz h ↦ hn ⟨z, h, hz.1⟩))

end Quadrisecants.Face
