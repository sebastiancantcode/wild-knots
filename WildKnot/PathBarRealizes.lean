module

public import WildKnot.PathBarLayerWeights

@[expose] public section

/-!
# Propagation of the meridional identity from the round core

On the middle torus of the parent, replacing its core with the child
core does not change any Berry winding. Equality on this torus determines
the winding on the whole open layer. Restricting to the child torus now
recovers the same calibration there, in the preferred framing.
-/

namespace WildKnot
open Topology Set unitInterval PathBar TubeLift TubeLift.Collar TubeLift.Framing
open Standard (winding loopClass)
noncomputable section

namespace TubeLift.Stage
variable (s : Stage)

theorem core_subset : range s.core ⊆ range s.chart :=
  fun _ ⟨x,hx⟩ => ⟨axis (Placement.param x),hx⟩

theorem core_small : range s.core ⊆ closedCore s := by
  rintro _ ⟨x,rfl⟩
  apply (in_core s (axis (Placement.param x))).mpr
  change ‖(0:ℂ)‖ ≤ 3/4
  norm_num

def mid : C(Boundary,ℂ × ℝ) := s.chart.comp middle

theorem mid_outside (x : Boundary) : s.mid x ∉ closedCore s :=
  (sectionMid s x).property.2

def midPhase : C(Boundary,Angle) :=
  Berry.phaseOn s.core s.mid (fun x h => s.mid_outside x (s.core_small h))

def calibrated : Prop :=
  ∀ p : Path mark mark, winding s.midPhase (loopClass p) = -winding across (loopClass p)

end TubeLift.Stage

namespace Clasp.Layer
open Cyclic

variable {s t : Stage}

def finitePhase (s t : Stage) : C(↥(openLayer s t),Angle) :=
  Berry.phaseOn t.core ⟨Subtype.val,continuous_subtypeVal⟩ (fun x h => x.property.2 (t.core_small h))

variable (r : ℕ) [NeZero r] (a b : Scale)
    (he : t.chart = s.chart.comp (tube.insert r (Wall.framing r) a b))

theorem finite_parent (p : Path mark mark) :
    winding ((finitePhase s t).comp (parent (tucked_of_insert he))) (loopClass p) =
      winding s.midPhase (loopClass p) := by
  have h := tucked_of_insert he
  have hw : Winds s t.core := by
    let t' : Stage := { t with degree := r }
    have e : step tube Wall.framing r s t' := ⟨NeZero.pos r,rfl,a,b,he⟩
    exact (Winds.core t').parent e
  exact Berry.winding_move (u := s.mid)
    (h := fun x h' => s.mid_outside x (s.core_small h'))
    (k := fun x h' => s.mid_outside x (h (t.core_subset h')))
    (hw.homotopic_core (t.core_subset.trans h)) s.mid_outside (loopClass p)

theorem finite_formula (hs : s.calibrated) {x : openLayer s t} (p : Path x x) :
    winding (finitePhase s t) (loopClass p) =
      Wall.epi.meridian r (p.map (liftMap r a b he).continuous) := by
  rw [← Weight.angle_loop]
  refine eq_of_parent r a b he _ (link r a b he) ?_ p
  intro q
  rw [link_parent,Weight.pull_val,Weight.angle_loop,← Standard.winding_comp,
    finite_parent r a b he,hs q]

include he in
theorem inherit_calibration (hs : s.calibrated) : t.calibrated := by
  intro p
  have e := finite_formula r a b he hs (p.map (child (tucked_of_insert he)).continuous)
  exact e.trans (link_child r a b he p)

end Clasp.Layer

namespace Clasp
open Layer

theorem Run.inherit_calibration {r n : ℕ} [NeZero r] {s t : Stage} (R : Run s t r n)
    (hs : s.calibrated) : ∀ j, (R.atStage j).calibrated := by
  apply Fin.induction
  · rw [R.first]
    exact hs
  · intro j ih
    exact Layer.inherit_calibration r (R.innerScale j) (R.outerScale j) (R.insertion j) ih

theorem branch_calibrated (h : start.calibrated) (i : ℕ) :
    (exampleBranch.stages i).calibrated := by
  induction i with
  | zero =>
    rw [show exampleBranch.stages 0 = start from exampleBranch.branch.start]
    exact h
  | succ i ih =>
    have hx := (run i).inherit_calibration ih (Fin.last _)
    rw [(run i).last] at hx
    exact hx

theorem Ambient.realizes_of_start (h : start.calibrated) (i : ℕ) : Ambient.Realizes i false := by
  intro j x p
  exact finite_formula (degree i) ((run i).innerScale j) ((run i).outerScale j)
    ((run i).insertion j) ((run i).inherit_calibration (branch_calibrated h i) j.castSucc) p

end Clasp
end
end WildKnot
