module

public import WildKnot.FramingOuterCoefficients
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

/-!
# Transport on the physical boundaries of a layer

The inclusion of the inner boundary, in the parameters of the child,
differs from the preferred lift by a radial homotopy. The inclusion of
the outer boundary agrees exactly with the unscaled one. Consequently
the systems on successive closed layers agree on loops of the common
boundary and are isomorphic by a diagonal change of frame.
-/

namespace WildKnot
noncomputable section

namespace PathBar.Total
variable {X W V Y Z : Type} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace V] [TopologicalSpace Y] [TopologicalSpace Z]
    {b : X} {c : W} {d : V} {p : C(Y,X)} {R : Routes b} {χ : Loops b →* Coeff}
    {q : C(Y,W)} {S : Routes c} {ψ : Loops c →* Coeff}
    {l : C(Y,V)} {T : Routes d} {φ : Loops d →* Coeff}

theorem Agree.trans (h : Agree p R χ q S ψ) (k : Agree q S ψ l T φ) :
    Agree p R χ l T φ := fun x a => (h x a).trans (k x a)

def Agree.comparison (h : Agree p R χ q S ψ) :
    Clasp.Comparison (complex p R χ) (complex q S ψ) where
  forward := h.map
  backward := h.symm.map
  left := h.into.homotopy
  right := h.symm.into.homotopy

/-- Homotopic maps induce equal transports on loops. This comparison
does not require any fixed point of the homotopy. -/
theorem agree_of_homotopy (p : C(Y,X)) (R : Routes b) (χ : Loops b →* Coeff)
    {f g : C(Z,Y)} (H : f.Homotopy g) :
    Agree (p.comp f) R χ (p.comp g) R χ := by
  intro z a
  have h := congrArg χ (R.close_eq ((Path.Homotopic.map_trans_evalAt H a).map p))
  change transport p R χ ((a.map f.continuous).trans (H.evalAt z)) =
    transport p R χ ((H.evalAt z).trans (a.map g.continuous)) at h
  rw [transport_trans,transport_trans,mul_comm _ (transport p R χ (H.evalAt z))] at h
  exact mul_left_cancel₀ (transport_nonzero p R χ (H.evalAt z)) h

end PathBar.Total

namespace Clasp.Layer
open TubeLift TubeLift.Collar TubeLift.Framing PathBar Wall

variable (r : ℕ) [NeZero r] (a b : Scale) {s t : Stage}
    (he : t.chart = s.chart.comp (tube.insert r (framing r) a b))

def equivalence (r : ℕ) [NeZero r] (τ : Framing) (a b : Scale) {s t : Stage}
    (he : t.chart = s.chart.comp (tube.insert r τ a b)) :
    ContinuousMap.HomotopyEquiv (layer s t) (Cyclic.Upstairs r) :=
  Cyclic.between r τ a b he t.chart_mem_interior (tube.insert_mem_interior (NeZero.pos r) τ a b)

abbrev realization (he : t.chart = s.chart.comp (tube.insert r (framing r) a b)) :=
  (Cyclic.between r (framing r) a b he t.chart_mem_interior
    (tube.insert_mem_interior (NeZero.pos r) _ _ _)).toFun

abbrev inner (he : t.chart = s.chart.comp (tube.insert r (framing r) a b)) :=
  (realization r a b he).comp (innerWall he t.chart_mem_interior)

abbrev outer (he : t.chart = s.chart.comp (tube.insert r (framing r) a b)) :=
  (realization r a b he).comp (outerWall he (tube.insert_inside r _ _ _))

theorem outer_eq : outer r a b he =
    Outer.outer r 1 (by constructor <;> norm_num) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  refine (Cyclic.between_outer r _ a b he _ _ x).trans ?_
  refine Prod.ext rfl (Subtype.ext ?_)
  change x.val.2.val = (1 : ℝ) • x.val.2.val
  rw [one_smul]

def inner_homotopy (he : t.chart = s.chart.comp (tube.insert r (framing r) a b)) :
    (inner r a b he).Homotopy (border r) :=
  (ContinuousMap.Homotopy.refl (Cyclic.asLift r).symm.toContinuousMap).comp
    (Cyclic.unscale r a b ((r : ℤ) * twistNumber) he t.chart_mem_interior
      (tube.insert_mem_interior (NeZero.pos r) _ _ _))

abbrev Matches (r : ℕ) [NeZero r] (rev : Bool) (f : C(Boundary,Cyclic.Upstairs r)) :=
  Total.Agree ((Cyclic.projection r).comp f) epi.routes (epi.localSystem r rev).χ
    ((Cyclic.projection r).comp (border r)) epi.routes (epi.localSystem r rev).χ

theorem inner_matches (rev : Bool) : Matches r rev (inner r a b he) :=
  Total.agree_of_homotopy _ _ _ (inner_homotopy r a b he)

theorem outer_matches (rev : Bool) : Matches r rev (outer r a b he) := by
  rw [outer_eq]
  exact Outer.matching _ _ _ rev

abbrev complex (r : ℕ) [NeZero r] (rev : Bool) (f : C(Boundary,Cyclic.Upstairs r)) :=
  Total.complex ((Cyclic.projection r).comp f) epi.routes (epi.localSystem r rev).χ

def matched (rev : Bool) {u : Stage} (a' b' : Scale)
    (he' : u.chart = t.chart.comp (tube.insert r (framing r) a' b')) :
    Comparison (complex r rev (inner r a b he)) (complex r rev (outer r a' b' he')) :=
  ((inner_matches r a b he rev).trans (outer_matches r a' b' he' rev).symm).comparison

theorem inner_transport (rev : Bool) {x : Boundary} (p : Path x x) :
    Total.transport ((Cyclic.projection r).comp (inner r a b he))
      epi.routes (epi.localSystem r rev).χ p =
        signed rev WildKnot.t ^ Standard.winding across (Standard.loopClass p) *
        signed (!rev) (WildKnot.s r) ^ Standard.winding along (Standard.loopClass p) :=
  (inner_matches r a b he rev _ p).trans (border_transport_all r rev p)

theorem outer_transport (rev : Bool) {x : Boundary} (p : Path x x) :
    Total.transport ((Cyclic.projection r).comp (outer r a b he))
      epi.routes (epi.localSystem r rev).χ p =
        signed rev WildKnot.t ^ Standard.winding across (Standard.loopClass p) *
        signed (!rev) (WildKnot.s r) ^ Standard.winding along (Standard.loopClass p) :=
  (outer_matches r a b he rev _ p).trans (border_transport_all r rev p)

end Clasp.Layer
end
end WildKnot
