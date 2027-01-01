import Quadrisecants.Separation

/-!
# Uniform signs on two terminal intervals
-/
namespace Quadrisecants.Slit
open Set

theorem small_tail {γ : ℝ → ℂ} {a ε : ℝ} (ha : a < 1) (hp : 0 < ε)
    (hc : ContinuousOn γ (Icc 0 1)) (he : γ 1 = 0) :
    ∃ b ∈ Ico a 1, 0 ≤ b ∧ ∀ t ∈ Ico b 1, ‖γ t‖ < ε := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousWithinAt_iff.mp
    (hc 1 (right_mem_Icc.mpr zero_le_one)) ε hp
  have hl : max a (max 0 (1-δ)) < 1 := max_lt ha (max_lt zero_lt_one (by linarith))
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  obtain ⟨hab,hb₀,hδ⟩ := (show a < b ∧ 0 < b ∧ 1-δ < b by simpa only [max_lt_iff] using hb)
  refine ⟨b,⟨hab.le,hb'⟩,hb₀.le,fun t ht => ?_⟩
  have d : dist t 1 < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1]
  simpa [he] using h (show t ∈ Icc (0 : ℝ) 1 from ⟨hb₀.le.trans ht.1,ht.2.le⟩) d

theorem orient {x y : ℝ} {f g : ℝ → ℝ} (hx : x < 1) (hy : y < 1)
    (hm : ∀ s ∈ Ico x 1, ∀ t ∈ Ico y 1, f s * g t < 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ Ico x 1, 0 < σ * f s) ∧ ∀ t ∈ Ico y 1, σ * g t < 0 := by
  have hs := left_mem_Ico.mpr hx
  have ht := left_mem_Ico.mpr hy
  rcases mul_neg_iff.mp (hm x hs y ht) with ⟨hp,hn⟩|⟨hn,hp⟩
  · refine ⟨1,Or.inl rfl,?_,?_⟩
    · intro s h
      rw [one_mul]
      exact ((mul_neg_iff.mp (hm s h y ht)).resolve_right (fun e => hn.not_ge e.2.le)).1
    · intro t h
      rw [one_mul]
      exact ((mul_neg_iff.mp (hm x hs t h)).resolve_right (fun e => hp.not_ge e.1.le)).2
  · refine ⟨-1,Or.inr rfl,?_,?_⟩
    · intro s h
      rw [neg_one_mul,neg_pos]
      exact ((mul_neg_iff.mp (hm s h y ht)).resolve_left (fun e => hp.not_ge e.2.le)).1
    · intro t h
      rw [neg_one_mul,neg_neg_iff_pos]
      exact ((mul_neg_iff.mp (hm x hs t h)).resolve_left (fun e => hn.not_ge e.1.le)).2

end Quadrisecants.Slit
