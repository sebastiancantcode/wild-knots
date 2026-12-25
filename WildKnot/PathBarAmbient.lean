module

public import WildKnot.PathBarWinding
public import WildKnot.PathBarOverlap

@[expose] public section

/-!
# The ambient coefficient system on the nested clasp

On every open region the axis phase differs, up to homotopy, from the
angular coordinate of the cyclic model by a continuous real function.
The Berry phase can be computed using the next finite-stage core, since
it deforms to the limiting knot within a closed subtube disjoint from
that whole region. Thus calibration reduces to the core winding identity
on finite-stage complements.
-/

namespace WildKnot
open Topology Set unitInterval
noncomputable section

namespace TubeLift
open Collar

/-- A tube whose longitudinal coordinate records the standard angular
coordinate up to a single-valued real correction. -/
def Stage.axisCorrect (s : Stage) : Prop :=
  ∃ f : C(Solid,ℝ), ∀ x, AngularAxis.standard.angle (s.chart x) = x.1 + (f x : Angle)

theorem axisCorrect_start : start.axisCorrect := by
  refine ⟨0,fun x => ?_⟩
  change AngularAxis.standard.angle (Standard.chart x) = x.1 + ((0:ℝ):Angle)
  rw [(AngularAxis.standard_chart x).2,AddCircle.coe_zero,add_zero]

variable {s t : Stage} {K : Curves}

/-- The lift correction is divided by the covering degree. The framing
and both transverse scalings preserve the angular coordinate. -/
theorem Stage.axisCorrect.child {P : Tube} {θ : ℕ → Framing} {r : ℕ}
    (hs : s.axisCorrect) (e : step P θ r s t) : t.axisCorrect := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨_,_,a,b,he⟩ := e
  let v := a.map.comp (θ r).change.toContinuousMap
  have hv : Continuous (fun x => Lift.cover r (v x)) :=
    (v.continuous.fst.nsmul r).prodMk v.continuous.snd
  let g : C(Solid,ℝ) := ⟨fun x => P.F (Lift.cover r (v x)) / (r:ℝ),
    (P.F.continuous.comp hv).div_const _⟩
  let m := P.insert r (θ r) a b
  refine ⟨g + f.comp m,fun x => ?_⟩
  rw [he,ContinuousMap.comp_apply,hf]
  change ((θ r).change x).1 + (g x : Angle) + (f (m x) : Angle) =
    x.1 + ((g x + f (m x) : ℝ) : Angle)
  rw [(θ r).first,AddCircle.coe_add,add_assoc]

/-- The straightening stays in the smaller closed subtube whenever the
curve does. In particular the whole open overlap can serve as a test space. -/
theorem Winds.homotopic_core (h : Winds s K) (hc : range K ⊆ closedCore s) :
    s.core.HomotopicWith K (fun L => range L ⊆ closedCore s) := by
  obtain ⟨q,f,hq,hf,_⟩ := h
  have bound (p : I × Circle) : ‖p.1.val • (q p.2).2.val‖ ≤ 3/4 := by
    rw [norm_smul,Real.norm_of_nonneg p.1.2.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans
    rw [← in_core,hq]
    exact hc (mem_range_self _)
  let z (p : I × Circle) : Standard.Disk :=
    ⟨p.1.val • (q p.2).2.val, Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact (bound p).trans (by norm_num))⟩
  have hz : Continuous z := by
    have h₁ : Continuous (fun p : I × Circle => p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have h₂ : Continuous (fun p : I × Circle => (q p.2).2.val) :=
      continuous_subtypeVal.comp (q.continuous.comp continuous_snd).snd
    exact (h₁.smul h₂).subtype_mk _
  let u (p : I × Circle) := Placement.param p.2 + ((p.1.val * f p.2 : ℝ) : Angle)
  have hu : Continuous u := by
    have h₁ : Continuous (fun p : I × Circle => p.1.val * f p.2) := by fun_prop
    exact (Placement.param.continuous.comp continuous_snd).add
      ((AddCircle.continuous_mk' _).comp h₁)
  let G : C(I × Circle, ℂ × ℝ) :=
    ⟨fun p => s.chart (u p,z p),s.chart.continuous.comp (hu.prodMk hz)⟩
  have left (x : Circle) : G (0,x) = s.core x := by
    apply congrArg s.chart
    apply Prod.ext
    · change Placement.param x + ((0 * f x : ℝ) : Angle) = Placement.param x
      simp
    · apply Subtype.ext
      exact zero_smul ℝ _
  have right (x : Circle) : G (1,x) = K x := by
    rw [← hq]
    apply congrArg s.chart
    apply Prod.ext
    · change Placement.param x + ((1 * f x : ℝ) : Angle) = (q x).1
      rw [one_mul,hf]
    · apply Subtype.ext
      exact one_smul ℝ _
  refine ⟨⟨⟨G,left,right⟩,?_⟩⟩
  intro u'
  rintro _ ⟨x,rfl⟩
  exact (in_core s (u (u',x),z (u',x))).mpr (bound _)

end TubeLift

namespace Clasp
open TubeLift TubeLift.Collar PathBar
open Standard (winding loopClass)

theorem Run.correct {r n : ℕ} {s t : Stage} (R : Run s t r n) (h : s.axisCorrect) :
    ∀ j, (R.atStage j).axisCorrect := by
  apply Fin.induction
  · rw [R.first]
    exact h
  · exact fun j ih => ih.child (R.next j)

theorem correct_branch (i : ℕ) : (exampleBranch.stages i).axisCorrect := by
  induction i with
  | zero =>
    rw [show exampleBranch.stages 0 = start from exampleBranch.branch.start]
    exact axisCorrect_start
  | succ i ih =>
    have h := (run i).correct ih (Fin.last _)
    rw [(run i).last] at h
    exact h

variable (i : ℕ)

theorem stage_correct (j : Fin (i+2)) : (stage i j).axisCorrect :=
  (run i).correct (correct_branch i) j

theorem stage_winds : ∀ j, Winds (stage i j) knot := by
  apply Fin.reverseInduction
  · rw [stage,(run i).last]
    exact limit_winds exampleBranch.branch (i+1)
  · exact fun j ih => ih.parent ((run i).next j)

theorem core_homotopy (j : Fin (i+2)) :
    (stage i j).core.HomotopicWith knot (fun L => range L ⊆ closedCore (stage i j)) :=
  (stage_winds i j).homotopic_core (stage_core i j)

namespace Ambient

def axis : C(↥complement,Angle) :=
  ⟨fun x => AngularAxis.standard.angle x.val, continuous_iff_continuousAt.mpr
    fun x => (AngularAxis.standard.continuousAt x.property.1).comp continuousAt_subtypeVal⟩

def berry : C(↥complement,Angle) :=
  Berry.phaseOn knot ⟨Subtype.val,continuous_subtypeVal⟩ (fun x => x.property.2)

def phases := axis.prodMk berry

variable (j : Fin (i+1))

def childPhase : C(↥(region i j),Angle) :=
  Berry.phaseOn (stage i j.succ).core ⟨Subtype.val,continuous_subtypeVal⟩ (by
    intro x
    rintro ⟨u,h⟩
    exact avoids_axis x ⟨Placement.param u,h⟩)

theorem berry_winding {x : region i j} (p : Path x x) :
    winding (berry.comp (regionInclusion i j)) (loopClass p) =
      winding (childPhase i j) (loopClass p) :=
  Berry.winding_move (h := fun x => show x.val ∉ range (stage i j.succ).core from
      fun ⟨u,h⟩ => avoids_axis x ⟨Placement.param u,h⟩)
    (u := (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥(region i j),ℂ × ℝ)))
    (k := fun x => (region_inside i j x.property).2)
    (core_homotopy i j.succ) (fun x => x.property.2) (loopClass p)

/-- Read the parent solid-torus coordinates after pushing the inner
collar to the child boundary. -/
def parentCoordinates : C(↥(region i j),Solid) :=
  (read (stage i j.castSucc) (stage i j.succ)).comp (ontoClosed ((run i).tucked j))

theorem parent_angle (x : region i j) :
    (parentCoordinates i j x).1 =
      Cyclic.upperAngle (degree i) ((regionEquiv i j).toFun x) := rfl

def axisMotion : C(I × ↥(region i j),Angle) :=
  (axis.comp (regionInclusion i j)).comp (pushMotion ((run i).tucked j))

def pushedAxis : C(↥(region i j),Angle) :=
  ⟨fun x => axisMotion i j (1,x),
    (axisMotion i j).continuous.comp (continuous_const.prodMk continuous_id)⟩

def axisHomotopy : (axis.comp (regionInclusion i j)).Homotopy (pushedAxis i j) where
  toContinuousMap := axisMotion i j
  map_zero_left x := congrArg (axis.comp (regionInclusion i j)) (push_zero ((run i).tucked j) x)
  map_one_left _ := rfl

/-- The chart error on the entire region is a continuous real gauge. -/
theorem pushedAxis_correction :
    ∃ g : C(↥(region i j),ℝ), ∀ x, pushedAxis i j x =
      Cyclic.upperAngle (degree i) ((regionEquiv i j).toFun x) + (g x : Angle) := by
  obtain ⟨f,hf⟩ := stage_correct i j.castSucc
  refine ⟨f.comp (parentCoordinates i j),fun x => ?_⟩
  rw [← parent_angle,ContinuousMap.comp_apply,← hf]
  exact congrArg AngularAxis.standard.angle (chart_read (ontoClosed ((run i).tucked j) x)).symm

theorem axis_winding {x : region i j} (p : Path x x) :
    winding (axis.comp (regionInclusion i j)) (loopClass p) =
      winding (Cyclic.upperAngle (degree i))
        (loopClass (p.map (regionEquiv i j).toFun.continuous)) := by
  obtain ⟨g,hg⟩ := pushedAxis_correction i j
  rw [Standard.winding_homotopy (axisHomotopy i j),← Standard.winding_comp]
  exact Standard.winding_corrected g hg _

/-- The only remaining calibration is meridional, involving a finite-stage
core in place of the limit. The bit permits either orientation convention. -/
def Realizes (neg : Bool) : Prop :=
  ∀ (j : Fin (i+1)) (x : region i j) (p : Path x x),
    winding (childPhase i j) (loopClass p) =
      if neg then -Wall.epi.meridian (degree i) (p.map (regionEquiv i j).toFun.continuous)
      else Wall.epi.meridian (degree i) (p.map (regionEquiv i j).toFun.continuous)

abbrev coefficients (mer axial : Bool) :=
  angleCharacter (Standard.signed_ne mer) (Wall.signed_axis_ne (degree i) axial)

theorem calibrated_signed (mer axial : Bool) (hm : Realizes i (mer != axial)) :
    Calibrated i phases angleRoutes (coefficients i mer axial) (!axial) := by
  intro j x p
  change Total.transport ((axis.comp (regionInclusion i j)).prodMk
      (berry.comp (regionInclusion i j))) angleRoutes (coefficients i mer axial) p =
    Total.transport (Cyclic.projection (degree i)) Wall.epi.routes
      (Wall.epi.localSystem (degree i) (!axial)).χ (p.map (regionEquiv i j).toFun.continuous)
  rw [coefficients,angle_transport,Wall.epi.transport_loop,Bool.not_not,
    axis_winding,berry_winding,hm j x p]
  cases mer <;> cases axial <;> simp [signed,zpow_neg]

theorem calibrated (rev : Bool)
    (hm : ∀ (j : Fin (i+1)) (x : region i j) (p : Path x x),
      winding (childPhase i j) (loopClass p) =
        Wall.epi.meridian (degree i) (p.map (regionEquiv i j).toFun.continuous)) :
    Calibrated i phases angleRoutes (coefficients i (!rev) (!rev)) rev := by
  have h : Realizes i ((!rev) != (!rev)) := by simpa [Realizes] using hm
  simpa using calibrated_signed i (!rev) (!rev) h

end Ambient
end Clasp
end
end WildKnot
