import Quadrisecants.LiftedSplitDiagramPull
import Quadrisecants.LiftedSplitOpen

/-! Finite realization for a diagram on a cover in arbitrary linear
coordinates. Connectedness is needed only on the overlap and union. -/

namespace Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
open Set Complement.Hurewicz
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V W : Set E}

private theorem path_connected_preimage (e : E ≃L[ℝ] Space) (h : IsPathConnected U) :
    IsPathConnected (e.symm ⁻¹' U) := by
  have := isPathConnected_iff_pathConnectedSpace.mp h
  exact isPathConnected_iff_pathConnectedSpace.mpr (chart e U).pathConnectedSpace

theorem realize_equiv (e : E ≃L[ℝ] Space) (cover : U ∪ V = W) (u : U ⊆ W) (v : V ⊆ W) (x : ↥(U ∩ V))
    (A : G →* FundamentalGroup U (ContinuousMap.inclusion inter_subset_left x))
    (B : J →* FundamentalGroup V (ContinuousMap.inclusion inter_subset_right x))
    (C : S ≃* FundamentalGroup ↥(U ∩ V) x)
    (D : FundamentalGroup W (ContinuousMap.inclusion (inter_subset_left.trans u) x) →* Γ)
    (ai : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x (C s) = A (i s))
    (bj : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x (C s) = B (j s))
    (ag : ∀ g, D (FundamentalGroup.map (ContinuousMap.inclusion u) _ (A g)) = φ g)
    (bh : ∀ h, D (FundamentalGroup.map (ContinuousMap.inclusion v) _ (B h)) = ψ h)
    (ou : IsOpen U) (ov : IsOpen V) (cw : IsPathConnected W)
    (cs : IsPathConnected (U ∩ V)) (ex : Exhausts (e.symm ⁻¹' W)) (X Y Z) :
    Nonempty (Realization φ ψ i j X Y Z) :=
  (of_equiv e cover u v x A B C D ai bj ag bh).realize
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous)
    (path_connected_preimage e cw) (path_connected_preimage e cs) ex X Y Z

end
end Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
