import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! The Hermitian matrix defining the complex line over a nonzero point of
three-space in the Hopf bundle. Its square is its trace times itself. -/

namespace Quadrisecants.Spin

open scoped ComplexConjugate

noncomputable def radius (v : ℂ × ℝ) : ℝ := Real.sqrt (‖v.1‖ ^ 2 + v.2 ^ 2)

noncomputable def project (v : ℂ × ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (((radius v + v.2 : ℝ) : ℂ) * w.1 + conj v.1 * w.2,
   v.1 * w.1 + ((radius v - v.2 : ℝ) : ℂ) * w.2)

theorem radius_cont : Continuous radius := by
  unfold radius
  fun_prop

theorem cont : Continuous (Function.uncurry project) := by
  unfold Function.uncurry project radius
  fun_prop

theorem positive {v : ℂ × ℝ} (hv : v ≠ 0) : 0 < radius v := by
  apply Real.sqrt_pos.mpr
  by_cases h : v.1 = 0
  · have hn : v.2 ≠ 0 := fun he ↦ hv (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg _)

theorem linear (v : ℂ × ℝ) (w : ℂ × ℂ) (a : ℝ) :
    project v (a • w) = a • project v w := by
  apply Prod.ext <;> simp only [project, Prod.smul_fst, Prod.smul_snd, Complex.real_smul] <;> ring

theorem square (v : ℂ × ℝ) (w : ℂ × ℂ) :
    project v (project v w) = (2 * radius v : ℝ) • project v w := by
  have det : ((radius v + v.2 : ℝ) : ℂ) * ((radius v - v.2 : ℝ) : ℂ) =
      v.1 * conj v.1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← sq_sub_sq,
      radius, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_sub_cancel_right]
  have tr : ((2 * radius v : ℝ) : ℂ) =
      ((radius v + v.2 : ℝ) : ℂ) + ((radius v - v.2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    ring
  apply Prod.ext <;> simp only [project, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, tr]
  · linear_combination -w.1 * det
  · linear_combination -w.2 * det

theorem exists_vector {v : ℂ × ℝ} (hv : v ≠ 0) : ∃ w, project v w ≠ 0 := by
  by_cases h : radius v + v.2 = 0
  · have hn : radius v - v.2 ≠ 0 := by
      intro e
      rw [← sub_eq_zero.mp e] at h
      exact (add_pos (positive hv) (positive hv)).ne' h
    refine ⟨(0, 1), fun he ↦ hn (Complex.ofReal_eq_zero.mp ?_)⟩
    simpa [project] using congrArg Prod.snd he
  · refine ⟨(1, 0), fun he ↦ h (Complex.ofReal_eq_zero.mp ?_)⟩
    simpa [project] using congrArg Prod.fst he

end Quadrisecants.Spin
