import Quadrisecants.SpinMatrix
import Mathlib.Analysis.Normed.Module.Normalize

/-! The two nonvanishing coordinates of a Hopf lift on the respective
hemispheres and their transition on the equator. -/

namespace Quadrisecants.Spin

variable {v : ℂ × ℝ} {w : ℂ × ℂ}

private theorem second_row (e : project v w = (2 * radius v : ℝ) • w) :
    v.1 * w.1 = (radius v + v.2) • w.2 := by
  have h := congrArg Prod.snd e
  simp only [project, Prod.smul_snd, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [Complex.real_smul, Complex.ofReal_add]
  linear_combination h

theorem upper (hv : v ≠ 0) (hw : w ≠ 0) (e : project v w = (2 * radius v : ℝ) • w)
    (hz : 0 ≤ v.2) : w.1 ≠ 0 := by
  intro h
  have he := second_row e
  rw [h, mul_zero] at he
  exact hw (Prod.ext h ((smul_eq_zero.mp he.symm).resolve_left
    (add_pos_of_pos_of_nonneg (positive hv) hz).ne'))

theorem lower (hv : v ≠ 0) (hw : w ≠ 0) (e : project v w = (2 * radius v : ℝ) • w)
    (hz : v.2 ≤ 0) : w.2 ≠ 0 := by
  intro h
  have he := congrArg Prod.fst e
  simp only [project, Prod.smul_fst, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, h, mul_zero, add_zero] at he
  have eq : (radius v - v.2) • w.1 = 0 := by
    rw [Complex.real_smul, Complex.ofReal_sub]
    linear_combination -he
  exact hw (Prod.ext ((smul_eq_zero.mp eq).resolve_left
    (sub_pos.mpr (hz.trans_lt (positive hv))).ne') h)

theorem equator (hv : v ≠ 0) (hw : w ≠ 0) (e : project v w = (2 * radius v : ℝ) • w)
    (hz : v.2 = 0) :
    NormedSpace.normalize w.2 / NormedSpace.normalize w.1 = NormedSpace.normalize v.1 := by
  have hn : NormedSpace.normalize w.1 ≠ 0 :=
    mt (NormedSpace.normalize_eq_zero_iff _).mp (upper hv hw e hz.ge)
  have he := second_row e
  rw [hz, add_zero] at he
  apply (div_eq_iff hn).mpr
  rw [← NormedSpace.normalize_smul_of_pos (positive hv) w.2, ← he]
  simp only [NormedSpace.normalize, norm_mul, mul_inv, Complex.real_smul, Complex.ofReal_mul]
  ring

end Quadrisecants.Spin
