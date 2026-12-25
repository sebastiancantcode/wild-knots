module

public import WildKnot.PathBarFillLayer

@[expose] public section

/-!
# Integral characters are detected on the outer torus

An additive weight that kills the inner meridian can be shifted to the
parent boundary. First subtract its inner longitude multiple of the axis
class, so it vanishes on the entire inner band. The axis coordinate stays
fixed under the shift, so the correction cancels out. For an arbitrary
weight, subtract a multiple of the diagram meridian. That meridian takes
the same unit value on the inner and outer meridians, giving equality of
the two meridional values of every weight.
-/

namespace WildKnot.Clasp.Layer
open Topology Set unitInterval PathBar TubeLift TubeLift.Collar TubeLift.Framing Cyclic
open Standard (winding loopClass)
noncomputable section

variable {s t : Stage} (h : Tucked s t)

def parent (h : Tucked s t) := (fromParent h).comp (sectionMid s)
def child (h : Tucked s t) := (fromChild h).comp (sectionMid t)

theorem coord_parent (x : Boundary) : coord s t (parent h x) = x.val.1 := by
  have e : unpack s open_in (parent h x) = middle x :=
    s.emb.injective (chart_unpack s _ _)
  have he := congrArg Prod.fst e
  exact he

theorem coord_outward : (coord s t).comp (outward h) = coord s t :=
  ContinuousMap.ext fun x => coord_parent h (outerPoint s t x)

theorem outward_meridian :
    ((slope 0 1).map (parent h).continuous).map (outward h).continuous =
      Path.refl (outward h (parent h mark)) := by
  apply Path.ext
  funext z
  change parent h (parameter (coord s t (parent h (slope 0 1 z)),0)) =
    parent h (parameter (coord s t (parent h mark),0))
  rw [coord_parent,coord_parent]
  change parent h (parameter ((((0:ℤ) • z.val : ℝ) : Angle),0)) = parent h (parameter (0,0))
  simp

def linkWeight (r : ℕ) [NeZero r] : Weight (Upstairs r) where
  val := Wall.epi.meridian r
  congr e := by rw [Epimorphism.meridian,Epimorphism.meridian,
    Routes.close_eq _ (e.map (projection r))]
  trans p q := by
    rw [Epimorphism.meridian,Epimorphism.meridian,Epimorphism.meridian,
      Path.map_trans,Routes.close_trans,map_mul,Fox.Link.exponent_mul]
    abel

variable (r : ℕ) [NeZero r] (a b : Scale)
    (he : t.chart = s.chart.comp (tube.insert r (Wall.framing r) a b))

def liftMap (he : t.chart = s.chart.comp (tube.insert r (Wall.framing r) a b)) :=
  (openBetween r (Wall.framing r) a b he).toFun

def link (he : t.chart = s.chart.comp (tube.insert r (Wall.framing r) a b)) :
    Weight (openLayer s t) := (linkWeight r).pull (liftMap r a b he)

def childMapHom : ((liftMap r a b he).comp (child (tucked_of_insert he))).Homotopy
    (Wall.border r) := by
  refine ((childHom r a b he).compContinuousMap (sectionMid t)).cast rfl ?_
  exact ContinuousMap.ext fun x => congrArg (Wall.border r) (orient_mid t x)

def parentMapHom : ((liftMap r a b he).comp (parent (tucked_of_insert he))).Homotopy
    (Wall.Outer.outer r 1 (by norm_num)) := by
  refine ((parentHom r (Wall.framing r) a b he).compContinuousMap (sectionMid s)).cast rfl ?_
  exact ContinuousMap.ext fun x => congrArg (Wall.Outer.outer r 1 (by norm_num)) (orient_mid s x)

theorem link_child (p : Path mark mark) :
    ((link r a b he).pull (child (tucked_of_insert he))).val p =
      -winding across (loopClass p) :=
  ((linkWeight r).homotopy (childMapHom r a b he) p).trans (Wall.border_meridian r p)

theorem link_parent (p : Path mark mark) :
    ((link r a b he).pull (parent (tucked_of_insert he))).val p =
      -winding across (loopClass p) :=
  ((linkWeight r).homotopy (parentMapHom r a b he) p).trans
    (Wall.Outer.outer_meridian r 1 (by norm_num) p)

def coordHom : (coord s t).Homotopy ((upperAngle r).comp (liftMap r a b he)) where
  toContinuousMap := (coord s t).comp (pushMotion (tucked_of_insert he))
  map_zero_left x := congrArg (coord s t) (push_zero (tucked_of_insert he) x)
  map_one_left _ := rfl

theorem coord_child (p : Path mark mark) :
    ((Weight.angle (coord s t)).pull (child (tucked_of_insert he))).val p =
      winding along (loopClass p) := by
  rw [Weight.pull_val,Weight.angle_loop,Standard.winding_homotopy (coordHom r a b he)]
  have h := (Weight.angle (upperAngle r)).homotopy (childMapHom r a b he) p
  rw [Weight.angle_loop,Weight.angle_loop,Wall.border_winding] at h
  exact h

variable (A : Weight (openLayer s t))

theorem shift_if_meridian
    (hm : (A.pull (child (tucked_of_insert he))).val (slope 0 1) = 0)
    {x : openLayer s t} (p : Path x x) :
    A.val p = A.val (p.map (outward (tucked_of_insert he)).continuous) := by
  let H := tucked_of_insert he
  let n := (A.pull (child H)).val (slope 1 0)
  let B := A.add ((Weight.angle (coord s t)).scale (-n))
  have expr {y : openLayer s t} (q : Path y y) :
      B.val q = A.val q + -n * winding (coord s t) (loopClass q) := by
    change A.val q + -n * (Weight.angle _).val q = _
    rw [Weight.angle_loop]
  have hz : (B.pull (child H)).Vanishes := by
    apply Weight.boundary_zero
    · change n + -n * ((Weight.angle (coord s t)).pull (child H)).val (slope 1 0) = 0
      rw [coord_child r a b he,slope_along]
      ring
    · change (A.pull (child H)).val (slope 0 1) +
        -n * ((Weight.angle (coord s t)).pull (child H)).val (slope 0 1) = 0
      rw [coord_child r a b he,slope_along,hm,mul_zero,add_zero]
  have hshift := shift_val H B (Weight.band_zero t _ hz) p
  rw [expr,expr,← Standard.winding_comp,coord_outward] at hshift
  exact add_right_cancel hshift

theorem meridians :
    (A.pull (child (tucked_of_insert he))).val (slope 0 1) =
      (A.pull (parent (tucked_of_insert he))).val (slope 0 1) := by
  let H := tucked_of_insert he
  let m := (A.pull (child H)).val (slope 0 1)
  let B := A.add ((link r a b he).scale m)
  have hchild : (B.pull (child H)).val (slope 0 1) = 0 := by
    change m + m * ((link r a b he).pull (child H)).val (slope 0 1) = 0
    rw [link_child,slope_across]
    ring
  have hp := shift_if_meridian r a b he B hchild ((slope 0 1).map (parent H).continuous)
  rw [outward_meridian,Weight.refl_val] at hp
  change (A.pull (parent H)).val (slope 0 1) +
    m * ((link r a b he).pull (parent H)).val (slope 0 1) = 0 at hp
  rw [link_parent,slope_across,mul_neg,mul_one,← sub_eq_add_neg] at hp
  exact (sub_eq_zero.mp hp).symm

/-- All integral holonomy in an open clasp layer is detected on its
outer torus, including in an arbitrarily deep cyclic lift. -/
theorem vanishes_of_parent (hp : (A.pull (parent (tucked_of_insert he))).Vanishes) :
    A.Vanishes := by
  intro x p
  have hm := (meridians r a b he A).trans (hp _ _)
  rw [shift_if_meridian r a b he A hm]
  exact hp _ (p.map (outerPoint s t).continuous)

theorem eq_of_parent (B : Weight (openLayer s t))
    (hp : ∀ p : Path mark mark, (A.pull (parent (tucked_of_insert he))).val p =
      (B.pull (parent (tucked_of_insert he))).val p)
    {x : openLayer s t} (p : Path x x) : A.val p = B.val p := by
  let D := A.add (B.scale (-1))
  have hz (q : Path mark mark) : (D.pull (parent (tucked_of_insert he))).val q = 0 := by
    change (A.pull (parent (tucked_of_insert he))).val q +
      -1 * (B.pull (parent (tucked_of_insert he))).val q = 0
    rw [hp]
    ring
  have h := vanishes_of_parent r a b he D (Weight.boundary_zero _ (hz _) (hz _)) _ p
  change A.val p + -1 * B.val p = 0 at h
  omega

end
end WildKnot.Clasp.Layer
