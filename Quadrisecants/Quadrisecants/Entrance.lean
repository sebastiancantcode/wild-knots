import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Entrances to the slit disk

The principal argument of the negative point gives a strip coordinate
away from the nonnegative real slit. Taking the last circle hit leaves
the entire remaining path strictly inside that circle.
-/

namespace Quadrisecants.Slit

open Set

theorem entrance {z : ℂ} (hz : ¬ (z.im = 0 ∧ 0 ≤ z.re)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, - ((‖z‖ : ℝ) : ℂ) *
      Complex.exp ((((2*t - 1) * Real.pi : ℝ) : ℂ) * Complex.I) = z := by
  have hu : (-z).arg < Real.pi := by
    apply (Complex.arg_le_pi _).lt_of_ne
    intro h
    obtain ⟨hr, hi⟩ := Complex.arg_eq_pi_iff.mp h
    rw [Complex.neg_re] at hr
    rw [Complex.neg_im, neg_eq_zero] at hi
    exact hz ⟨hi, (neg_neg_iff_pos.mp hr).le⟩
  have hl : -1 < (-z).arg / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos, neg_one_mul]
    exact Complex.neg_pi_lt_arg _
  have hu' := (div_lt_one Real.pi_pos).mpr hu
  let t := ((-z).arg / Real.pi + 1) / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    unfold t
    constructor <;> linarith
  have he : 2*t - 1 = (-z).arg / Real.pi := by unfold t; linarith
  refine ⟨t, ht, ?_⟩
  rw [he, div_mul_cancel₀ _ Real.pi_pos.ne', neg_mul]
  have hp := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at hp
  rw [hp, neg_neg]

lemma trim {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) (he : γ 1 = 0) {ρ : ℝ}
    (hp : 0 < ρ) (hi : ρ < ‖γ 0‖) :
    ∃ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ = ρ ∧ ∀ u ∈ Ioc t 1, ‖γ u‖ < ρ := by
  let hits := {t ∈ Icc (0 : ℝ) 1 | ‖γ t‖ = ρ}
  have hk : IsCompact hits := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq h.norm continuousOn_const) (sep_subset _ _)
  have hend : ‖γ 1‖ < ρ := by rwa [he, norm_zero]
  have cross {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : ρ ≤ ‖γ u‖) :
      ∃ v ∈ hits, u ≤ v := by
    have hs : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.1
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc' hu.2 (h.norm.mono hs) ⟨hend.le, hr⟩
    exact ⟨v, ⟨hs hv, heq⟩, hv.1⟩
  obtain ⟨v, hv, _⟩ := cross (left_mem_Icc.mpr zero_le_one) hi.le
  obtain ⟨t, ⟨ht, heq⟩, hmax⟩ := hk.exists_isMaxOn ⟨v,hv⟩ continuousOn_id
  have ht1 : t < 1 := ht.2.lt_of_ne fun he' => hend.ne (he' ▸ heq)
  refine ⟨t, ⟨ht.1, ht1⟩, heq, ?_⟩
  intro u hu
  apply lt_of_not_ge
  intro hr
  obtain ⟨w, hw, huw⟩ := cross ⟨ht.1.trans hu.1.le, hu.2⟩ hr
  exact hu.1.not_ge (huw.trans (hmax hw))

end Quadrisecants.Slit
