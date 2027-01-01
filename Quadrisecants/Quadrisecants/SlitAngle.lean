import Quadrisecants.SlitPolar
import Mathlib.Topology.Order.Compact

/-! Angular order on the slit disk and truncation near its tip. -/

noncomputable section
namespace Quadrisecants.Slit

open Set

def ray : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}

def angle (z : ℂ) : ℝ := (-z).arg

theorem continuousOn_angle : ContinuousOn angle rayᶜ := by
  refine Complex.continuousOn_arg.comp continuous_neg.continuousOn ?_
  intro z hz
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im,
    neg_pos, ne_eq, neg_eq_zero]
  exact or_iff_not_imp_left.mpr fun h he => hz ⟨he, le_of_not_gt h⟩

theorem angle_strict {ρ a b : ℝ} (hp : 0 < ρ) (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (h : a < b) :
    angle (polar ρ (0,a)) < angle (polar ρ (0,b)) := by
  rw [angle, angle, arg_neg_polar hp ha, arg_neg_polar hp hb]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left h two_pos) 1)
    Real.pi_pos

theorem recover {z w : ℂ} (h₁ : ‖z‖ = ‖w‖) (h₂ : angle z = angle w) : z = w := by
  unfold angle at h₂
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, h₁, h₂, ← norm_neg w, Complex.norm_mul_exp_arg_mul_I] at h
  exact neg_injective h.symm

/-- Stop before reaching the tip, at a radius no greater than the minimum
radius attained by the path avoiding the slit. -/
theorem shorten {g β : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (he : g 1 = 0)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, β t ∉ ray) :
    ∃ r ∈ Ico (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖g r‖ ≤ ‖β t‖ := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hβ.norm
  have hp : 0 < ‖β s‖ := norm_pos_iff.mpr fun e => hn s hs (e ▸ by simp [ray])
  by_cases h : ‖g 0‖ ≤ ‖β s‖
  · exact ⟨0, left_mem_Ico.mpr zero_lt_one, fun _ ht => h.trans (hmin ht)⟩
  have htip : ‖g 1‖ < ‖β s‖ := by rwa [he, norm_zero]
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' zero_le_one hg.norm
    ⟨htip.le, le_of_not_ge h⟩
  exact ⟨r, ⟨hr.1, hr.2.lt_of_ne fun e => htip.ne (e ▸ heq)⟩,
    fun _ ht => heq.le.trans (hmin ht)⟩

end Quadrisecants.Slit
