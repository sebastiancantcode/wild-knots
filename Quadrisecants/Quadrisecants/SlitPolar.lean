import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Polar coordinates on the slit disk

The longitudinal coordinate gives exponential decay of the radius.
The two transverse boundaries map to the positive real ray. On the
open strip the principal argument of the negated point recovers the
angular coordinate without crossing its branch cut.
-/

noncomputable section
namespace Quadrisecants.Slit

open Set Filter
open scoped Topology Real

def polar (ρ : ℝ) (x : ℝ × ℝ) : ℂ :=
  -((ρ * Real.exp (-x.1) : ℝ) : ℂ) *
    Complex.exp ((((2 * x.2 - 1) * Real.pi : ℝ) : ℂ) * Complex.I)

variable {ρ : ℝ} {x y : ℝ × ℝ}

theorem continuous_polar (ρ : ℝ) : Continuous (polar ρ) := by
  unfold polar
  fun_prop

theorem norm_polar_abs (ρ : ℝ) (x : ℝ × ℝ) :
    ‖polar ρ x‖ = |ρ| * Real.exp (-x.1) := by
  rw [polar, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem norm_polar (hρ : 0 < ρ) (x : ℝ × ℝ) :
    ‖polar ρ x‖ = ρ * Real.exp (-x.1) := by
  rw [norm_polar_abs, abs_of_pos hρ]

theorem polar_ne_zero (hρ : 0 < ρ) (x : ℝ × ℝ) : polar ρ x ≠ 0 := by
  rw [← norm_pos_iff, norm_polar hρ]
  exact mul_pos hρ (Real.exp_pos _)

theorem norm_polar_le (hρ : 0 < ρ) (hx : 0 ≤ x.1) : ‖polar ρ x‖ ≤ ρ := by
  rw [norm_polar hρ]
  exact mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

@[simp] theorem polar_zero (ρ s : ℝ) :
    polar ρ (s, 0) = ((ρ * Real.exp (-s) : ℝ) : ℂ) := by
  simp [polar, neg_mul, Complex.exp_neg_pi_mul_I]

@[simp] theorem polar_one (ρ s : ℝ) :
    polar ρ (s, 1) = ((ρ * Real.exp (-s) : ℝ) : ℂ) := by
  simp only [polar, mul_one, show (2 : ℝ) - 1 = 1 by linarith, one_mul,
    Complex.exp_pi_mul_I, mul_neg_one, neg_neg]

theorem angle_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (2 * t - 1) * π ∈ Ioo (-π) π := by
  constructor
  · have h : (-1 : ℝ) < 2 * t - 1 := by linarith [ht.1]
    simpa using mul_lt_mul_of_pos_right h Real.pi_pos
  · have h : 2 * t - 1 < (1 : ℝ) := by linarith [ht.2]
    simpa using mul_lt_mul_of_pos_right h Real.pi_pos

/-- Negating the chart value places its argument strictly inside the
principal branch interval. -/
theorem arg_neg_polar (hρ : 0 < ρ) (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    Complex.arg (-polar ρ x) = (2 * x.2 - 1) * π := by
  rw [polar, neg_mul, neg_neg, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hρ (Real.exp_pos _))
    (Ioo_subset_Ioc_self (angle_mem hx))

theorem neg_polar_mem_slitPlane (hρ : 0 < ρ) (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    -polar ρ x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, arg_neg_polar hρ hx]
  exact ⟨(angle_mem hx).2.ne, neg_ne_zero.mpr (polar_ne_zero hρ x)⟩

theorem polar_avoids (hρ : 0 < ρ) (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    polar ρ x ∉ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  rintro ⟨him, hre⟩
  have h := neg_polar_mem_slitPlane hρ hx
  simp [Complex.mem_slitPlane_iff, him, hre.not_gt] at h

theorem fst_eq_of_polar_eq (hρ : 0 < ρ) (he : polar ρ x = polar ρ y) : x.1 = y.1 := by
  have hn := congrArg norm he
  rw [norm_polar hρ, norm_polar hρ] at hn
  exact neg_injective (Real.exp_injective (mul_left_cancel₀ hρ.ne' hn))

theorem polar_injective (hρ : 0 < ρ) (hx : x.2 ∈ Ioo (0 : ℝ) 1)
    (hy : y.2 ∈ Ioo (0 : ℝ) 1) (he : polar ρ x = polar ρ y) : x = y := by
  refine Prod.ext (fst_eq_of_polar_eq hρ he) ?_
  have h := arg_neg_polar hρ hx
  rw [he, arg_neg_polar hρ hy] at h
  exact mul_left_cancel₀ two_ne_zero (sub_left_inj.mp (mul_right_cancel₀ Real.pi_ne_zero h.symm))

theorem injOn_polar (hρ : 0 < ρ) : InjOn (polar ρ) (Ici 0 ×ˢ Ioo 0 1) :=
  fun _ hx _ hy => polar_injective hρ hx.2 hy.2

/-- Convergence to the slit tip is uniform over the entire transverse
coordinate, including both copies of the slit. -/
theorem polar_small (ρ : ℝ) : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ x : ℝ × ℝ,
    (N : ℝ) ≤ x.1 → dist 0 (polar ρ x) < ε := by
  intro ε hε
  have ht : Tendsto (fun s : ℝ => |ρ| * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |ρ|
  obtain ⟨s, hs⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_gt s
  refine ⟨N, ?_⟩
  intro x hx
  rw [dist_zero_left, norm_polar_abs]
  exact hs _ (hN.le.trans hx)

end Quadrisecants.Slit
