module

public import WildKnot.BerryAdapted
public import WildKnot.PathBarWinding

@[expose] public section

/-!
# Four samples on a meridian

Deform the difference loop to a family whose successive quarter turns
are the vectors (−Re x,0,−Im x), (0,1,0), (−1,0,0), (0,−1,0).
The product trace is the complex conjugate of x divided by four.
-/

namespace WildKnot.Berry.Round
open Topology unitInterval Set Real
open scoped ComplexConjugate
noncomputable section

def pole (x : Circle) : Vector := (-(x.val.re : ℂ),-x.val.im)
def north : Vector := (Complex.I,0)
def west : Vector := (-1,0)
def south : Vector := (-Complex.I,0)

theorem unit_sq (x : Circle) : x.val.re ^ 2 + x.val.im ^ 2 = 1 := by
  rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]

theorem radius_pole (x : Circle) : radius (pole x) = 1 := by
  unfold radius pole
  simp only [norm_neg,Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,
    neg_sq,← pow_two]
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,unit_sq x,Real.sqrt_one]

theorem tail_product :
    project north * project west * project south =
      !![Complex.I / 4,-1/4; -1/4,-Complex.I/4] := by
  have hn : radius north = 1 := by simp [north,radius]
  have hw : radius west = 1 := by simp [west,radius]
  have hs : radius south = 1 := by simp [south,radius]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,project,Matrix.smul_apply,smul_eq_mul,
      scale,numerator,hn,hw,hs] <;>
    norm_num [north,west,south,Complex.conj_I] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem trace_four (x : Circle) :
    amplitude [pole x,north,west,south] = conj x.val / 4 := by
  simp only [amplitude,ordered_cons,ordered_nil,mul_one,
    ← mul_assoc (project north) (project west),tail_product]
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,project,Matrix.smul_apply,smul_eq_mul,scale,
    numerator,radius_pole,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Complex.ext <;> norm_num [pole] <;> ring

theorem phase_four (x : Circle) :
    argument (amplitude [pole x,north,west,south]) = -Placement.param x := by
  rw [trace_four,argument]
  have h : conj x.val / 4 ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr (Circle.coe_ne_zero x)) (by norm_num)
  rw [AngularAxis.dir_eq h,Standard.phase_unique (r := 1/4) (by norm_num) x⁻¹ h (by
    rw [Circle.coe_inv_eq_conj]
    push_cast
    ring)]
  apply Placement.param.symm.injective
  rw [Placement.param.symm_apply_apply,show Placement.param.symm (-Placement.param x) =
    AddCircle.toCircle (-Placement.param x) from AddCircle.homeomorphCircle_apply _ _,
    AddCircle.toCircle_neg,← AddCircle.homeomorphCircle_apply (one_ne_zero : (1:ℝ) ≠ 0)]
  exact congrArg Inv.inv (Placement.param.symm_apply_apply x).symm

end
end WildKnot.Berry.Round
