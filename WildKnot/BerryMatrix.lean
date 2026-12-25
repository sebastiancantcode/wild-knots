module

public import WildKnot.Exterior
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Spin projectors on punctured three-space

The Euclidean norm in the formula for a spin projector is distinguished
from the product norm on ℂ × ℝ. A short step in the product norm excludes
antipodal directions. For those pairs the overlap of projectors is nonzero.
-/

namespace WildKnot.Berry

open scoped ComplexConjugate
noncomputable section

abbrev Vector := ℂ × ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def radius (x : Vector) : ℝ := Real.sqrt (‖x.1‖^2 + x.2^2)

theorem radius_sq (x : Vector) : radius x ^ 2 = ‖x.1‖^2 + x.2^2 :=
  Real.sq_sqrt (by positivity)

theorem radius_sq_coords (x : Vector) :
    radius x ^ 2 = x.1.re ^ 2 + x.1.im ^ 2 + x.2^2 := by
  rw [radius_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two,pow_two]

theorem radius_pos {x : Vector} (h : x ≠ 0) : 0 < radius x := by
  apply Real.sqrt_pos.mpr
  by_cases hz : x.1 = 0
  · have ht : x.2 ≠ 0 := fun he => h (Prod.ext hz he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) (sq_nonneg _)

theorem radius_continuous : Continuous radius := by unfold radius; fun_prop

def dot (x y : Vector) : ℝ := x.1.re*y.1.re + x.1.im*y.1.im + x.2*y.2

def Adjacent (x y : Vector) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ¬ ∃ a : ℝ, 0 < a ∧ y = (-a) • x

theorem adjacent_of_dist {x y : Vector} (h : dist y x < ‖x‖) : Adjacent x y := by
  refine ⟨fun e => ?_,fun e => ?_,?_⟩
  · rw [e,dist_zero_right,norm_zero] at h
    exact (norm_nonneg _).not_gt h
  · rw [e,dist_zero_left] at h
    exact (lt_irrefl _ h)
  · rintro ⟨a,ha,rfl⟩
    rw [dist_eq_norm,show (-a) • x - x = (-a-1) • x by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith : -a-1 < 0)] at h
    nlinarith [norm_nonneg x]

theorem balance (x y : Vector) :
    radius (radius y • x + radius x • y)^2 =
      2 * radius x * radius y * (radius x * radius y + dot x y) := by
  rw [radius_sq_coords]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.add_re,
    Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,dot]
  linear_combination -(radius y)^2 * radius_sq_coords x - (radius x)^2 * radius_sq_coords y

theorem dot_ne {x y : Vector} (h : Adjacent x y) :
    radius x * radius y + dot x y ≠ 0 := by
  intro he
  have hz : radius y • x + radius x • y = 0 := by
    by_contra hn
    have ht := sq_pos_of_pos (radius_pos hn)
    rw [balance,he,mul_zero] at ht
    exact (lt_irrefl _ ht)
  refine h.2.2 ⟨(radius x)⁻¹ * radius y,
    mul_pos (inv_pos.mpr (radius_pos h.1)) (radius_pos h.2.1),?_⟩
  rw [neg_smul,mul_smul,← smul_neg,← eq_neg_of_add_eq_zero_right hz,
    inv_smul_smul₀ (radius_pos h.1).ne']

def numerator (x : Vector) : Mat :=
  !![(radius x : ℂ) + x.2, conj x.1; x.1, (radius x : ℂ) - x.2]

def scale (x : Vector) : ℂ := (2 * (radius x : ℂ))⁻¹

/-- The projector onto the positive eigenline of the spin matrix. -/
def project (x : Vector) : Mat := scale x • numerator x

theorem scale_ne {x : Vector} (h : x ≠ 0) : scale x ≠ 0 :=
  inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (radius_pos h).ne'))

theorem det_zero (x : Vector) : (project x).det = 0 := by
  rw [project,Matrix.det_smul]
  suffices (numerator x).det = 0 by rw [this,mul_zero]
  rw [Matrix.det_fin_two]
  change ((radius x : ℂ) + x.2) * ((radius x : ℂ) - x.2) - conj x.1 * x.1 = 0
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,← sq_sub_sq]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,radius_sq]
  push_cast
  ring

theorem project_trace {x : Vector} (h : x ≠ 0) : (project x).trace = 1 := by
  rw [project,Matrix.trace_smul,Matrix.trace_fin_two,smul_eq_mul]
  change scale x * ((radius x + (x.2 : ℂ)) + ((radius x : ℂ) - x.2)) = 1
  rw [show ((radius x + (x.2 : ℂ)) + ((radius x : ℂ) - x.2)) = 2 * (radius x : ℂ) by ring]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (radius_pos h).ne'))

theorem project_ne {x : Vector} (h : x ≠ 0) : project x ≠ 0 := by
  intro he
  have ht := project_trace h
  rw [he,Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- Rank-one compression in dimension two. -/
theorem compress (P A : Mat) (h : P.det = 0) :
    P * A * P = (A * P).trace • P := by
  rw [Matrix.det_fin_two] at h
  ext i j
  rw [Matrix.trace_fin_two,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num
  · linear_combination -A 1 1 * h
  · linear_combination A 0 1 * h
  · linear_combination A 1 0 * h
  · linear_combination -A 0 0 * h

@[simp] theorem project_sq (x : Vector) : project x * project x = project x := by
  by_cases h : x = 0
  · subst x
    simp [project,scale,radius]
  have e := compress (project x) 1 (det_zero x)
  rwa [mul_one,one_mul,project_trace h,one_smul] at e

theorem numerator_pair (x y : Vector) :
    (numerator x * numerator y).trace = 2 * ((radius x * radius y + dot x y : ℝ) : ℂ) := by
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,numerator,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Complex.ext <;> simp [dot] <;> ring

theorem overlap {x y : Vector} (h : Adjacent x y) :
    (project x * project y).trace ≠ 0 := by
  rw [project,project,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul,numerator_pair]
  exact mul_ne_zero (scale_ne h.1) (mul_ne_zero (scale_ne h.2.1)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (dot_ne h))))

end
end WildKnot.Berry
