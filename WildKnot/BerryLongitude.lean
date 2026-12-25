module

public import WildKnot.BerryMeridian

@[expose] public section

/-!
# The longitude of the round torus

The outer concentric circle contracts to a point above the plane of the
core by the straight-line homotopy. Hence every loop on this longitude
has vanishing Berry winding.
-/

namespace WildKnot.Berry.Round
open Topology unitInterval Set TubeLift
noncomputable section

def longTest : C(Circle,Vector) where
  toFun x := Standard.chart (Placement.param x, Standard.unitFiber 1)
  continuous_toFun := by fun_prop

theorem longMisses (x : Circle) : longTest x ∉ range start.core := by
  rw [start_eq]
  rintro ⟨z,h⟩
  have he := congrArg (fun y : Vector => ‖y.1‖) h
  change ‖z.val‖ = ‖(Standard.chart (Placement.param x, Standard.unitFiber 1)).1‖ at he
  rw [Circle.norm_coe, Standard.norm_chart] at he
  norm_num [Standard.radius,Standard.unitFiber] at he

def cone : C(I × Circle, Vector) where
  toFun p := ((1-p.1.val) • (longTest p.2).1, p.1.val)
  continuous_toFun := by fun_prop

theorem cone_zero (x : Circle) : cone (0,x) = longTest x := by
  change ((1-(0:I).val) • (longTest x).1, (0:I).val) = _
  simp only [show (0:I).val = (0:ℝ) from rfl,sub_zero,one_smul]
  exact Prod.ext rfl (by change (0:ℝ) = (1:ℂ).im / 2; simp)

theorem coneMisses (p : I × Circle) : cone p ∉ range start.core := by
  obtain ⟨t,x⟩ := p
  by_cases h : t = 0
  · rw [h,cone_zero]; exact longMisses x
  rw [start_eq]
  rintro ⟨z,e⟩
  exact h (Subtype.ext (congrArg Prod.snd e).symm)

def longHom : (phaseOn start.core longTest longMisses).Homotopy
    (ContinuousMap.const _ (angle (start.core,((0,1) : Vector)))) where
  toFun p := angle (start.core,cone p)
  continuous_toFun := (phaseOn start.core cone coneMisses).continuous
  map_zero_left x := congrArg (fun v => angle (start.core,v)) (cone_zero x)
  map_one_left x := by
    apply congrArg (fun v => angle (start.core,v))
    change ((1-(1:I).val) • (longTest x).1, (1:I).val) = (0,1)
    simp

theorem long_zero (p : Path (1:Circle) 1) :
    Standard.winding (phaseOn start.core longTest longMisses) (Standard.loopClass p) = 0 := by
  rw [Standard.winding_homotopy longHom]
  apply Int.cast_injective (α := ℝ)
  rw [Standard.winding_lift (ContinuousMap.const Circle (angle (start.core,((0,1) : Vector)))) p (ContinuousMap.const I
    (Clasp.Cyclic.realRep (angle (start.core,((0,1) : Vector))))) (fun _ => Clasp.Cyclic.coe_realRep (angle (start.core, ((0,1) : Vector))))]
  simp

end
end WildKnot.Berry.Round
