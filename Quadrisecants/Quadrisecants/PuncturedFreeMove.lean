import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

/-! Move a chosen puncture to the center without disturbing the
outer annulus. The displacement has Lipschitz constant less than one. -/

namespace Quadrisecants.PuncturedFree
open Set Metric
open scoped NNReal

theorem move {p : ℂ} {r : ℝ} (hp : p ∈ ball (0 : ℂ) r) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = p ∧ ∀ x, r ≤ ‖x‖ → e x = x := by
  have lt := mem_ball_zero_iff.mp hp
  have hr := (norm_nonneg p).trans_lt lt
  let v := r⁻¹ • p
  have hv : ‖v‖₊ < 1 := by
    change ‖r⁻¹ • p‖ < (1 : ℝ)
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
    exact lt
  let f (x : ℂ) := x + max (r - ‖x‖) 0 • v
  let l := ContinuousLinearEquiv.refl ℝ ℂ
  have approx : ApproximatesLinearOn f (l : ℂ →L[ℝ] ℂ) univ ‖v‖₊ := by
    intro x _ y _
    change ‖f x - f y - (x - y)‖ ≤ ‖v‖ * ‖x - y‖
    have e : f x - f y - (x - y) = (max (r - ‖x‖) 0 - max (r - ‖y‖) 0) • v := by
      rw [sub_smul]
      unfold f
      abel
    rw [e, norm_smul, Real.norm_eq_abs, mul_comm ‖v‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have small : ‖v‖₊ < ‖(l.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change ‖v‖₊ < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rwa [ContinuousLinearMap.nnNorm_id, inv_one]
  refine ⟨approx.toHomeomorph f (Or.inr small), ?_, ?_⟩
  · change f 0 = p
    unfold f v
    rw [norm_zero, sub_zero, max_eq_left hr.le, zero_add, ← mul_smul, mul_inv_cancel₀ hr.ne',
      one_smul]
  · intro x hx
    change f x = x
    rw [show f x = x + max (r - ‖x‖) 0 • v from rfl, max_eq_right (sub_nonpos.mpr hx),
      zero_smul, add_zero]

end Quadrisecants.PuncturedFree
