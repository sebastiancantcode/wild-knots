import Quadrisecants.OpenCutModels
import Quadrisecants.ArcIntegral
import Quadrisecants.IndicateCut

/-!
# Finite generation across an open cut

Use the local cut to lift the periods and the global cut to kill
integral characters. One path from the overlap fixes the same inside
homomorphism in both pushout squares.
-/

namespace Quadrisecants.Family.OpenCut
open Set Metric Trace VanKampen CollarCover LiftedPaths LiftedSplit.Grid CutLabels SupportDrop
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L B V : Set E} {A : ParamArc L} {R : ℝ}
    (C : OpenCut A R B V) (hd : Module.finrank ℝ E = 3)

include hd

set_option maxHeartbeats 1600000 in
theorem periods_along (x : ↥((B \ L) ∩ V)) {o : ↥(B \ L)} (p : Path (firstPoint x) o)
    (ind : LocallyIndicable (C.Γ o)) : Nonempty (KernelPeriods (C.φ o)) := by
  obtain ⟨T,⟨free⟩⟩ := C.free x
  obtain ⟨q,hq,ho⟩ := C.out
  have pc : IsPreconnected L := by
    rw [← A.image]
    exact isPreconnected_Icc.image _ A.cont
  have ex := Twist.exhausts_cut hd C.pos (coordinates hd) A.closed pc hq ho
  have path := A.path_connected hd isOpen_ball (convex_ball _ _).isPreconnected
    ⟨0,mem_ball_self C.pos⟩
  exact LiftedSplit.of_finite (C.localCover.pushout_along x p) free ind
    (C.localCover.realize_along x p (coordinates hd) (isOpen_ball.sdiff A.closed) path ex)

variable {K : Set E} {w : Window K} {P : Patch w L (ball (0:E) R)} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w) (s : B \ L ⊆ ball (0:E) ε)
include m h c s

set_option maxHeartbeats 1800000 in
theorem finite_range_along (x : ↥((B \ L) ∩ V)) {o : ↥(B \ L)} (p : Path (firstPoint x) o)
    (ind : LocallyIndicable (C.Γ o))
    (tree : TreeInput (FundamentalGroup _ o) (C.φ o).range) : (C.φ o).range.FG := by
  have op : IsOpen (B \ L) := C.op.sdiff A.closed
  let _ : PathConnectedSpace ↥(B \ L) := isPathConnected_iff_pathConnectedSpace.mp C.inside
  let _ : LocallyPathConnectedSpace ↥(B \ L) := op.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (P.Domain (B \ L)) :=
    (m.open_source s op).locallyPathConnectedSpace
  obtain ⟨lift⟩ := C.periods_along hd x p ind
  obtain ⟨U,⟨F⟩,ou,cu⟩ := BasedFrame.open_cover op o
  let pres := P.presentation_of_kernel F o C.e A.closed ou cu lift
  exact m.finite_range_of_pushouts h c s F pres (C.localCover.pushout_along x p)
    (C.wholeCover.pushout_along x p) (A.acyclic hd _) (fg_cut_image _ (C.fg x))
    (ind.subgroup _) tree

theorem finite_range_seam (x : ↥((B \ L) ∩ V))
    (ind : LocallyIndicable (C.Γ (firstPoint x)))
    (tree : TreeInput (FundamentalGroup _ (firstPoint x)) (C.φ (firstPoint x)).range) :
    (C.φ (firstPoint x)).range.FG :=
  C.finite_range_along hd m h c s x (Path.refl _) ind tree

theorem finite_range (o : ↥(B \ L)) (ind : LocallyIndicable (C.Γ o))
    (tree : TreeInput (FundamentalGroup _ o) (C.φ o).range) : (C.φ o).range.FG := by
  obtain ⟨x,hx⟩ := C.meet.nonempty
  let _ : PathConnectedSpace ↥(B \ L) := isPathConnected_iff_pathConnectedSpace.mp C.inside
  exact C.finite_range_along hd m h c s ⟨x,hx⟩ (PathConnectedSpace.somePath _ o) ind tree

theorem finite_range_of_grid (o : ↥(B \ L)) (ind : Indicate.GridCriterion)
    (tree : TreeInput (FundamentalGroup _ o) (C.φ o).range) : (C.φ o).range.FG :=
  C.finite_range hd m h c s o
    (Indicate.of_cut hd ind A C.pos C.out (ContinuousMap.inclusion C.e o)) tree

end
end Quadrisecants.Family.OpenCut
