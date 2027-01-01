import Quadrisecants.OpenCut
import Quadrisecants.LiftedSplitDiagramRealize

/-!
# Finite models for an open cut

The actual outside is the restriction of the given open set to the
ambient domain. This leaves the overlap unchanged. Conjugations in
the two groups with a moved basepoint cancel on the inside square.
-/

namespace Quadrisecants.VanKampen.CollarCover
open Set FundamentalGroup LiftedSplit LiftedSplit.Grid
noncomputable section

section
variable {E : Type*} [TopologicalSpace E] {O V T : Set E}
    (D : CollarCover O V T)

include D in
theorem restrict_cover : O ∪ (T ∩ V) = T := by
  refine Subset.antisymm (union_subset D.sub inter_subset_left) ?_
  intro x hx
  exact (D.cover hx).imp_right (fun h => ⟨hx,h⟩)

def restrictMeet (D : CollarCover O V T) : ↥(O ∩ V) ≃ₜ ↥(O ∩ (T ∩ V)) where
  toFun x := ⟨x.val,x.property.1,D.sub x.property.1,x.property.2⟩
  invFun x := ⟨x.val,x.property.1,x.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable (x : ↥(O ∩ V)) {o : O} (p : Path (firstPoint x) o)

theorem restrict_first (s : FundamentalGroup ↥(O ∩ V) x) :
    FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (D.restrictMeet x)
        (induced D.restrictMeet.toHomotopyEquiv x s) =
      (fundamentalGroupMulEquivOfPath p).symm (firstLeg x p s) := by
  refine Eq.trans ?_ ((fundamentalGroupMulEquivOfPath p).symm_apply_apply
    (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x s)).symm
  obtain ⟨s⟩ := s
  induction s using Path.Homotopic.Quotient.ind
  rfl

theorem restrict_second (s : FundamentalGroup ↥(O ∩ V) x) :
    FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) (D.restrictMeet x)
        (induced D.restrictMeet.toHomotopyEquiv x s) =
      FundamentalGroup.map D.secondMap x s := by
  obtain ⟨s⟩ := s
  induction s using Path.Homotopic.Quotient.ind
  rfl

theorem restrict_ambient (g : FundamentalGroup O o) :
    fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion D.sub).continuous)
      (FundamentalGroup.map (ContinuousMap.inclusion D.sub) (firstPoint x)
        ((fundamentalGroupMulEquivOfPath p).symm g)) =
    FundamentalGroup.map (ContinuousMap.inclusion D.sub) o g :=
  (map_conj (ContinuousMap.inclusion D.sub) p _).trans
    (congrArg (FundamentalGroup.map (ContinuousMap.inclusion D.sub) o)
      ((fundamentalGroupMulEquivOfPath p).apply_symm_apply g))

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O V T : Set E}
    (D : CollarCover O V T) (x : ↥(O ∩ V)) {o : O} (p : Path (firstPoint x) o)

set_option maxHeartbeats 1600000 in
theorem realize_along (e : E ≃L[ℝ] Space) (op : IsOpen T) (pc : IsPathConnected T)
    (ex : Twist.Exhausts (e.symm ⁻¹' T)) (X Y Z) :
    Nonempty (Realization (FundamentalGroup.map (ContinuousMap.inclusion D.sub) o)
      (D.lastLeg x p) (firstLeg x p) (FundamentalGroup.map D.secondMap x) X Y Z) := by
  have h : IsPathConnected (O ∩ (T ∩ V)) := by
    have := isPathConnected_iff_pathConnectedSpace.mp D.meet
    exact isPathConnected_iff_pathConnectedSpace.mpr D.restrictMeet.pathConnectedSpace
  exact Twist.LoopModel.realize_equiv e D.restrict_cover D.sub inter_subset_left
    (D.restrictMeet x) (fundamentalGroupMulEquivOfPath p).symm.toMonoidHom
    (MonoidHom.id _) (induced D.restrictMeet.toHomotopyEquiv x)
    (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion D.sub).continuous)).toMonoidHom
    (D.restrict_first x p) (D.restrict_second x) (D.restrict_ambient x p) (fun _ => rfl)
    D.openA (op.inter D.openV) pc h ex X Y Z

end
end Quadrisecants.VanKampen.CollarCover
