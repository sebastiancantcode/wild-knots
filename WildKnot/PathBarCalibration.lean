module

public import WildKnot.PathBarRealizes
public import WildKnot.BerryLongitude

@[expose] public section

/-!
# Calibration on every actual open region

The round longitude has zero Berry winding. The round meridian has
winding minus one, in agreement with the sign of the lifted diagram
character in the preferred framing. The propagation theorem carries
these values all the way to the limiting embedded circle.
-/

namespace WildKnot
open Topology Set unitInterval PathBar TubeLift TubeLift.Collar TubeLift.Framing
open Standard (winding loopClass)
noncomputable section

theorem Standard.winding_match {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f : C(X,Angle)} {g : C(Y,Angle)} {p : Path x x} {q : Path y y}
    (h : ∀ u, f (p u) = g (q u)) : winding f (loopClass p) = winding g (loopClass q) := by
  obtain ⟨_,a,ha⟩ := real_lift f p (Clasp.Cyclic.coe_realRep _)
  apply Int.cast_injective (α := ℝ)
  rw [Standard.winding_lift _ _ a.toContinuousMap ha,
    Standard.winding_lift _ _ a.toContinuousMap (fun u => (ha u).trans (h u))]

namespace TubeLift.Stage
variable (s : Stage)

def rim : C(Boundary,ℂ × ℝ) := s.chart.comp ⟨Subtype.val,continuous_subtypeVal⟩

theorem rim_clear (x : Boundary) : s.rim x ∉ range s.core := by
  intro h
  have e := (in_core s x.val).mp (s.core_small h)
  rw [x.property] at e
  norm_num at e

def rimPhase : C(Boundary,Angle) := Berry.phaseOn s.core s.rim s.rim_clear

def outwardRadius (u : I) := (7+u.val)/8

theorem radius_bounds (u : I) : 3/4 < outwardRadius u ∧ outwardRadius u ≤ 1 := by
  unfold outwardRadius
  constructor <;> linarith [u.property.1,u.property.2]

def annulus : C(I × Boundary,Solid) where
  toFun p := atRadius (outwardRadius p.1)
    ⟨le_trans (by norm_num) (radius_bounds _).1.le,(radius_bounds _).2⟩ p.2
  continuous_toFun := by dsimp [atRadius,outwardRadius]; fun_prop

theorem annulus_clear (p : I × Boundary) : s.chart (annulus p) ∉ range s.core := by
  intro h
  have e := (in_core s (annulus p)).mp (s.core_small h)
  unfold annulus at e
  exact (radius_bounds p.1).1.not_ge ((norm_atRadius _ ⟨le_trans (by norm_num) (radius_bounds _).1.le,(radius_bounds _).2⟩ p.2).symm.trans_le e)

theorem annulus_zero (x : Boundary) : annulus (0,x) = middle x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change outwardRadius 0 • x.val.2.val = (7/8:ℝ) • x.val.2.val
  simp [outwardRadius]

theorem annulus_one (x : Boundary) : annulus (1,x) = x.val := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change outwardRadius 1 • x.val.2.val = x.val.2.val
  rw [show outwardRadius 1 = 1 by norm_num [outwardRadius],one_smul]

def rimHom : s.midPhase.Homotopy s.rimPhase where
  toContinuousMap := Berry.phaseOn s.core (s.chart.comp annulus) s.annulus_clear
  map_zero_left x := congrArg (fun z => Berry.angle (s.core,s.chart z)) (annulus_zero x)
  map_one_left x := congrArg (fun z => Berry.angle (s.core,s.chart z)) (annulus_one x)

end TubeLift.Stage

namespace Berry.Round

theorem param_zero : Placement.param.symm 0 = 1 :=
  (AddCircle.homeomorphCircle_apply _ _).trans AddCircle.toCircle_zero

def once : Path (1:Circle) 1 where
  toContinuousMap := Berry.turn
  source' := by
    change Placement.param.symm ((0:ℝ):Angle) = 1
    rw [AddCircle.coe_zero,param_zero]
  target' := by
    change Berry.turn 1 = _
    rw [Berry.turn_end]
    change Placement.param.symm ((0:ℝ):Angle) = 1
    rw [AddCircle.coe_zero,param_zero]

theorem once_winding : Standard.winding Placement.param.toContinuousMap (loopClass once) = 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [Standard.winding_lift _ _ (⟨Subtype.val,continuous_subtypeVal⟩ : C(I,ℝ))
    (fun u => (Placement.param.apply_symm_apply (u.val : Angle)).symm)]
  change (1:ℝ) - 0 = ((1:ℤ):ℝ)
  norm_num

theorem rim_meridian : Standard.winding start.rimPhase (loopClass (slope 0 1)) = -1 := by
  refine (Standard.winding_match (g := Berry.phaseOn start.core test misses)
    (q := once) ?_).trans ?_
  · intro u
    apply congrArg (fun z => Berry.angle (start.core,z))
    change Standard.chart ((((0:ℤ) • u.val : ℝ):Angle),toDisk (((1:ℤ) • u.val : ℝ):Angle)) =
      Standard.chart (0,Standard.unitFiber (Placement.param.symm (u.val : Angle)))
    rw [zero_smul,one_smul,AddCircle.coe_zero]
    rfl
  · rw [winding,once_winding]

theorem rim_longitude : Standard.winding start.rimPhase (loopClass (slope 1 0)) = 0 := by
  refine (Standard.winding_match (g := Berry.phaseOn start.core longTest longMisses)
    (q := once) ?_).trans (long_zero once)
  intro u
  apply congrArg (fun z => Berry.angle (start.core,z))
  change Standard.chart ((((1:ℤ) • u.val : ℝ):Angle),toDisk (((0:ℤ) • u.val : ℝ):Angle)) =
    Standard.chart (Placement.param (Placement.param.symm (u.val : Angle)),Standard.unitFiber 1)
  rw [zero_smul,one_smul,AddCircle.coe_zero,Homeomorph.apply_symm_apply]
  exact congrArg (fun z => Standard.chart ((u.val:Angle),Standard.unitFiber z)) param_zero

theorem calibrated : start.calibrated := by
  intro p
  rw [Standard.winding_homotopy start.rimHom,← Weight.angle_loop,Weight.boundary_formula,
    Weight.angle_loop,Weight.angle_loop,rim_meridian,rim_longitude]
  ring

end Berry.Round

namespace Clasp.Ambient

theorem realizes (i : ℕ) : Realizes i false := realizes_of_start Berry.Round.calibrated i

theorem actual (i : ℕ) (rev : Bool) :
    Calibrated i phases angleRoutes (coefficients i rev rev) (!rev) :=
  calibrated_signed i rev rev (by simpa using realizes i)

end Clasp.Ambient
end
end WildKnot
