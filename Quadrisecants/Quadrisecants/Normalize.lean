import Quadrisecants.ExtendedSlit

namespace Quadrisecants.Slit

open Set

/-- Straighten a simple arc onto the unit real segment with its initial
point at the origin. -/
theorem normalize (hs : Straightening) {h : ℝ → ℂ} {l u : ℝ} (hlu : l < u)
    (hc : ContinuousOn h (Icc l u)) (hi : InjOn h (Icc l u)) :
    ∃ H : ℂ ≃ₜ ℂ, H (h l) = 0 ∧ (H ∘ h) '' Icc l u = Complex.ofReal '' Icc (0 : ℝ) 1 := by
  have hpos : 0 < (u - l) / 2 := half_pos (sub_pos.mpr hlu)
  let p := affineHomeomorph ((u - l) / 2) ((u + l) / 2) hpos.ne'
  have pl : p (-1) = l := by simp only [p, affineHomeomorph_apply]; ring
  have hp : p '' Icc (-1) 1 = Icc l u := by
    unfold p
    rw [affineHomeomorph_image_Icc _ _ _ _ hpos]
    congr 1
    ring
  have hm : MapsTo p (Icc (-1) 1) (Icc l u) := mapsTo_iff_image_subset.mpr hp.subset
  obtain ⟨H, hH⟩ := hs (h ∘ p) (hc.comp p.continuous.continuousOn hm)
    (hi.comp p.injective.injOn hm)
  let q := affineHomeomorph (1 / 2 : ℝ) (1 / 2) (by norm_num)
  let K := H.trans (affineHomeomorph (1 / 2 : ℂ) (1 / 2) (by norm_num))
  have hk : EqOn ((K ∘ h) ∘ p) (Complex.ofReal ∘ q) (Icc (-1) 1) := by
    intro t ht
    change 1 / 2 * H ((h ∘ p) t) + 1 / 2 = ((1 / 2 * t + 1 / 2 : ℝ) : ℂ)
    rw [hH t ht]
    push_cast
    rfl
  have hq : q '' Icc (-1) 1 = Icc 0 1 := by
    unfold q
    rw [affineHomeomorph_image_Icc _ _ _ _ (by norm_num)]
    norm_num
  refine ⟨K, ?_, ?_⟩
  · have h₀ := hk (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    simpa only [Function.comp_apply, pl, show q (-1) = 0 by
      norm_num [q, affineHomeomorph_apply], Complex.ofReal_zero] using h₀
  · rw [← hp, ← image_comp, image_congr hk, image_comp, hq]

end Quadrisecants.Slit
