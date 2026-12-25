module

public import WildKnot.BerryQuadrant
public import WildKnot.TubeLiftWinding

@[expose] public section

/-!
# The Berry character on a geometric meridian of the round circle

Interpolate from the round circle and its meridian to the four-sample
family. The imaginary part of the planar coordinate is unchanged. At
the two points where it vanishes, the remaining coordinates keep the
difference away from zero throughout. With the given order of projectors
the resulting phase is homotopic to minus the meridian coordinate.
-/

namespace WildKnot.Berry.Round
open Topology unitInterval Set TubeLift
noncomputable section

def test : C(Circle,Vector) where
  toFun x := Standard.chart (0,Standard.unitFiber x)
  continuous_toFun := by unfold Standard.unitFiber; fun_prop

theorem test_eq (x : Circle) :
    test x = (((1 + x.val.re / 2 : ℝ) : ℂ), x.val.im / 2) := by
  change (((1 + x.val.re / 2 : ℝ) : ℂ) * (Placement.param.symm 0).val, x.val.im / 2) = _
  rw [show Placement.param.symm 0 = AddCircle.toCircle (0:Angle) from
    AddCircle.homeomorphCircle_apply _ _,AddCircle.toCircle_zero,Circle.coe_one,mul_one]

theorem start_eq : start.core = roundCircle := ContinuousMap.ext Standard.core

def curve : C(I × Circle,Curves) :=
  ContinuousMap.curry (⟨fun p : (I × Circle) × Circle =>
    (1-p.1.1.val) • roundCircle p.2 + p.1.1.val • fan p.1.2 p.2,
      by unfold fan; fun_prop⟩ : C((I × Circle) × Circle,Vector))

def shift : C(I × Circle,Pairs) where
  toFun p := (curve p,(1-p.1.val) • test p.2)
  continuous_toFun := curve.continuous.prodMk (by fun_prop)

theorem shift_zero (x : Circle) : shift (0,x) = (start.core,test x) := by
  rw [start_eq]
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    change (1-(0:I).val) • roundCircle z + (0:I).val • fan x z = roundCircle z
    simp
  · change (1-(0:I).val) • test x = test x
    simp

theorem shift_one (x : Circle) : shift (1,x) = family x := by
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    change (1-(1:I).val) • roundCircle z + (1:I).val • fan x z = fan x z
    simp
  · change (1-(1:I).val) • test x = 0
    simp

theorem shift_free (p : I × Circle) : free (shift p) := by
  obtain ⟨t,x⟩ := p
  rintro ⟨z,hz⟩
  change (1-t.val) • ((z.val,(0:ℝ)) : Vector) + t.val • fan x z = (1-t.val) • test x at hz
  rw [test_eq] at hz
  have hi := congrArg (fun v : Vector => v.1.im) hz
  have hr := congrArg (fun v : Vector => v.1.re) hz
  have hv := congrArg Prod.snd hz
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.add_im,Complex.add_re,
    Complex.smul_im,Complex.smul_re,smul_eq_mul,Complex.ofReal_im,Complex.ofReal_re,fan_im,
    mul_zero,zero_add] at hi hr hv
  have he : z.val.im = 0 := by linarith
  rcases real_axis z he with he'|he'
  · have hx : x.val.re = 0 := by
      norm_num [fan,he'] at hr
      apply (mul_eq_zero.mp (show (1 + t.val)*x.val.re = 0 by linarith)).resolve_left
      linarith [t.property.1]
    have hy : x.val.im = 0 := by
      norm_num [fan,he'] at hv
      apply (mul_eq_zero.mp (show (1 + t.val)*x.val.im = 0 by linarith)).resolve_left
      linarith [t.property.1]
    exact Circle.coe_ne_zero x (Complex.ext hx hy)
  · norm_num [fan,he'] at hr
    have h : 0 < 1 + x.val.re / 2 := by
      have hb := abs_le.mp ((Complex.abs_re_le_norm x.val).trans_eq (Circle.norm_coe x))
      linarith [hb.1]
    linarith [mul_nonneg (sub_nonneg.mpr t.property.2) h.le]

theorem misses (x : Circle) : test x ∉ range start.core := by
  have h := shift_free (0,x)
  rw [shift_zero] at h
  exact h

def to_fan : (phaseOn start.core test misses).Homotopy (familyAngle family free_family) where
  toFun p := angle (shift p)
  continuous_toFun := (familyAngle shift shift_free).continuous
  map_zero_left x := congrArg angle (shift_zero x)
  map_one_left x := congrArg angle (shift_one x)

def meridian_homotopy :
    (phaseOn start.core test misses).Homotopy (-Placement.param.toContinuousMap) :=
  to_fan.trans fan_homotopy

/-- The sign is determined by the order of the factors in the trace. -/
theorem winding {x : Circle} (g : Standard.Loops x) :
    Standard.winding (phaseOn start.core test misses) g =
      -Standard.winding Placement.param.toContinuousMap g := by
  rw [Standard.winding_homotopy meridian_homotopy,Standard.winding_neg]

end
end WildKnot.Berry.Round
