import Quadrisecants.OpenCut

/-!
# Constructing open cuts from the overlap

Connectedness of the overlap forces connectedness of both sides in
the whole complement and of the exterior restricted to the ball.
Freeness and finite generation can also be checked at one point.
-/

namespace Quadrisecants.Family.OpenCut
open Set Metric FundamentalGroup
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L B V : Set E} {R : ℝ}
    (hd : Module.finrank ℝ E = 3) (A : ParamArc L)
    (pos : 0 < R) (out : ∃ p ∈ L, p ∉ ball (0 : E) R)
    (op : IsOpen B) (ov : IsOpen V) (sub : B ⊆ ball (0 : E) R)
    (cover : (B \ L) ∪ V = univ \ L) (meet : IsPathConnected ((B \ L) ∩ V))

include hd pos out op ov sub cover meet

theorem of_overlap
    (free : ∀ x : ↥((B \ L) ∩ V), ∃ T : Type u, Nonempty (FundamentalGroup _ x ≃* FreeGroup T))
    (fg : ∀ x : ↥((B \ L) ∩ V), Group.FG (FundamentalGroup _ x)) : OpenCut A R B V := by
  have whole := A.path_connected hd isOpen_univ isPreconnected_univ univ_nonempty
  have left : B \ L ⊆ univ \ L := subset_union_left.trans cover.subset
  have right : V ⊆ univ \ L := subset_union_right.trans cover.subset
  have inside := BoxBoundary.outside_connected ov (op.sdiff A.closed)
    (isOpen_univ.sdiff A.closed) right (cover.symm.subset.trans (union_comm _ _).subset)
    whole (show IsPathConnected (V ∩ (B \ L)) by rw [inter_comm]; exact meet)
  have outside := BoxBoundary.outside_connected (op.sdiff A.closed) ov
    (isOpen_univ.sdiff A.closed) left cover.symm.subset whole meet
  rw [inter_eq_self_of_subset_right left] at inside
  rw [inter_eq_self_of_subset_right right] at outside
  refine ⟨pos,out,op,ov,sub,cover,inside,meet,?_,outside,free,fg⟩
  exact BoxBoundary.outside_connected (op.sdiff A.closed) ov (isOpen_ball.sdiff A.closed)
    (sdiff_subset_sdiff_left sub)
    ((sdiff_subset_sdiff_left (subset_univ _)).trans cover.symm.subset)
    (A.path_connected hd isOpen_ball (convex_ball _ _).isPreconnected ⟨0,mem_ball_self pos⟩) meet

theorem of_point (x : ↥((B \ L) ∩ V)) {T : Type u}
    (free : FundamentalGroup _ x ≃* FreeGroup T) (fg : Group.FG (FundamentalGroup _ x)) :
    OpenCut A R B V := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp meet
  refine of_overlap hd A pos out op ov sub cover meet (fun y => ?_) (fun y => ?_)
  · let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)
    exact ⟨T,⟨e.trans free⟩⟩
  · let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)
    exact Group.fg_of_surjective (hG := fg) (f := e.toMonoidHom) e.surjective

end
end Quadrisecants.Family.OpenCut
