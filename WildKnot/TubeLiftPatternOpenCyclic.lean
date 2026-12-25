module

public import WildKnot.TubeLiftPatternOpenLayer
public import WildKnot.FramingOuterCoefficients

@[expose] public section

/-!
# A cyclic model of the open layer and of its two overlap maps

The outer overlap carries the unmodified peripheral coordinates. On the
inner overlap the framing appears, with the same convention as the
peripheral coefficient calculation. These identifications are homotopies
on the entire overlaps.
-/

namespace WildKnot.Clasp.Cyclic
open TubeLift TubeLift.Collar Framing Topology Set unitInterval
noncomputable section

variable {s t : Stage}

def fromParent (h : Tucked s t) : C(↥(band s),↥(openLayer s t)) :=
  ContinuousMap.inclusion (fun _ hx => ⟨hx.1,fun hy => hx.2 (h (core_subset t hy))⟩)

def fromChild (h : Tucked s t) : C(↥(band t),↥(openLayer s t)) :=
  ContinuousMap.inclusion (fun _ hx => ⟨h.inside (interior_subset hx.1),hx.2⟩)

theorem child_on_layer {f : C(Solid,Solid)} (he : t.chart = s.chart.comp f)
    (h : Tucked s t) (x : band t) :
    ontoClosed h (fromChild h x) = innerWall he t.chart_mem_interior (orient t x) := by
  apply Subtype.ext
  change Collar.slide t.chart t.emb 1 x.val = t.chart (radial 1 (coords t x))
  rw [← slide_in t.chart t.emb,coords,chart_unpack]

theorem mid_parent {f : C(Solid,Solid)} (he : t.chart = s.chart.comp f)
    (hi : ∀ v, dist (f v).2 Standard.center < 1) (h : Tucked s t) (x : Boundary) :
    intoOpen h (outerWall he hi x) = fromParent h (sectionMid s x) := by
  apply Subtype.ext
  change press layer_in (1,outerWall he hi x) = s.chart (middle x)
  rw [press_chart _ _ _ x.val rfl,squeeze_mid]

def parentOnLayer {f : C(Solid,Solid)} (he : t.chart = s.chart.comp f)
    (hi : ∀ v, dist (f v).2 Standard.center < 1) (h : Tucked s t) :
    ContinuousMap.Homotopy ((ontoClosed h).comp (fromParent h))
      ((outerWall he hi).comp (orient s)) := by
  let first := (ContinuousMap.Homotopy.refl ((ontoClosed h).comp (fromParent h))).comp
    (bandDeformation s).toHomotopy
  let last := (homClosed h).symm.compContinuousMap ((outerWall he hi).comp (orient s))
  refine first.trans (last.cast ?_ rfl)
  exact ContinuousMap.ext fun x => congrArg (ontoClosed h) (mid_parent he hi h (orient s x))

variable (r : ℕ) [NeZero r] (τ : Framing) (a b : Scale)

def openBetween (he : t.chart = s.chart.comp (tube.insert r τ a b)) :
    ContinuousMap.HomotopyEquiv (openLayer s t) (Upstairs r) :=
  (openEquiv (tucked_of_insert he)).trans
    (between r τ a b he t.chart_mem_interior (tube.insert_mem_interior (NeZero.pos r) τ a b))

def parentHom (he : t.chart = s.chart.comp (tube.insert r τ a b)) :
    ContinuousMap.Homotopy
      ((openBetween r τ a b he).toFun.comp (fromParent (tucked_of_insert he)))
      ((Wall.Outer.outer r 1 (by norm_num)).comp (orient s)) := by
  let g := (between r τ a b he t.chart_mem_interior
    (tube.insert_mem_interior (NeZero.pos r) τ a b)).toFun
  refine ((ContinuousMap.Homotopy.refl g).comp
    (parentOnLayer he (tube.insert_inside r τ a b) (tucked_of_insert he))).cast rfl ?_
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  refine (between_outer r τ a b he t.chart_mem_interior
    (tube.insert_mem_interior (NeZero.pos r) τ a b) (orient s x)).trans ?_
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (one_smul ℝ (orient s x).val.2.val).symm

def childHom (he : t.chart = s.chart.comp (tube.insert r (Wall.framing r) a b)) :
    ContinuousMap.Homotopy
      ((openBetween r (Wall.framing r) a b he).toFun.comp (fromChild (tucked_of_insert he)))
      ((Wall.border r).comp (orient t)) := by
  let H := unscale r a b ((r:ℤ)*Wall.twistNumber) he t.chart_mem_interior
    (tube.insert_mem_interior (NeZero.pos r) (Wall.framing r) a b)
  let k := (asLift r).symm.toContinuousMap
  refine ((ContinuousMap.Homotopy.refl k).comp (H.compContinuousMap (orient t))).cast ?_ ?_
  · apply ContinuousMap.ext
    intro x
    let g := (between r (Wall.framing r) a b he t.chart_mem_interior
      (tube.insert_mem_interior (NeZero.pos r) (Wall.framing r) a b)).toFun
    exact congrArg g (child_on_layer he (tucked_of_insert he) x).symm
  · exact ContinuousMap.ext fun _ => Subtype.ext rfl

end
end WildKnot.Clasp.Cyclic
