import Quadrisecants.ExtendedSlit
import Quadrisecants.RealIndex

namespace Quadrisecants.Slit

open Set

/-- Setwise straightening of a planar arc onto a fixed real segment. -/
def ArcTheorem : Prop :=
  ∀ f : ℝ → ℂ, ContinuousOn f (Icc (-1) 1) → InjOn f (Icc (-1) 1) →
    ∃ H : ℂ ≃ₜ ℂ, H '' (f '' Icc (-1) 1) = Complex.ofReal '' Icc (0 : ℝ) 1

/-- After setwise straightening, the real coordinate is an injective index.
Extend the index to the entire real line and undo it in the first coordinate. -/
theorem reindex (h : ArcTheorem) : Straightening := by
  intro f hc hi
  obtain ⟨H, hH⟩ := h f hc hi
  have him (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (H (f t)).im = 0 := by
    have hm : H (f t) ∈ Complex.ofReal '' Icc (0 : ℝ) 1 :=
      hH ▸ mem_image_of_mem H (mem_image_of_mem f ht)
    obtain ⟨r, _, hr⟩ := hm
    rw [← hr, Complex.ofReal_im]
  let g := fun t => (H (f t)).re
  have gc : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (H.continuous.comp_continuousOn hc)
  have gi : InjOn g (Icc (-1 : ℝ) 1) := by
    intro s hs t ht he
    exact hi hs ht (H.injective (Complex.ext he ((him s hs).trans (him t ht).symm)))
  obtain ⟨G, hG⟩ := extend_index gc gi
  let E := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨((H.trans E).trans (G.symm.prodCongr (Homeomorph.refl ℝ))).trans E.symm, ?_⟩
  intro t ht
  apply E.injective
  rw [Homeomorph.trans_apply, E.apply_symm_apply]
  change (G.symm (g t), (H (f t)).im) = (t, (0 : ℝ))
  rw [← hG t ht, G.symm_apply_apply, him t ht]

end Quadrisecants.Slit
