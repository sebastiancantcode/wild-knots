import Quadrisecants.LiftedSplitDiagram
import Quadrisecants.ComplementPullLoops

/-! Transport the entire diagram by one linear chart, so that all
basepoints and inclusions are compatible by construction. -/

namespace Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
open Set Complement.Hurewicz
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V W : Set E}

def of_equiv (e : E ≃L[ℝ] Space) (cover : U ∪ V = W) (u : U ⊆ W) (v : V ⊆ W) (x : ↥(U ∩ V))
    (A : G →* FundamentalGroup U (ContinuousMap.inclusion inter_subset_left x))
    (B : J →* FundamentalGroup V (ContinuousMap.inclusion inter_subset_right x))
    (C : S ≃* FundamentalGroup ↥(U ∩ V) x)
    (D : FundamentalGroup W (ContinuousMap.inclusion (inter_subset_left.trans u) x) →* Γ)
    (ai : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x (C s) = A (i s))
    (bj : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x (C s) = B (j s))
    (ag : ∀ g, D (FundamentalGroup.map (ContinuousMap.inclusion u) _ (A g)) = φ g)
    (bh : ∀ h, D (FundamentalGroup.map (ContinuousMap.inclusion v) _ (B h)) = ψ h) :
    LoopModel φ ψ i j (e.symm ⁻¹' U) (e.symm ⁻¹' V) (e.symm ⁻¹' W) := by
  let a := ContinuousMap.inclusion inter_subset_left x
  let b := ContinuousMap.inclusion inter_subset_right x
  let z := ContinuousMap.inclusion u a
  refine of_diagram (congrArg (fun T => e.symm ⁻¹' T) cover)
    (preimage_mono u) (preimage_mono v) (chart e _ x)
    ((loops e a).toMonoidHom.comp A) ((loops e b).toMonoidHom.comp B)
    (C.trans (loops e x)) (D.comp (loops e z).symm.toMonoidHom) ?_ ?_ ?_ ?_
  · intro s
    exact (loops_natural e inter_subset_left x (C s)).trans (congrArg (loops e a) (ai s))
  · intro s
    exact (loops_natural e inter_subset_right x (C s)).trans (congrArg (loops e b) (bj s))
  · intro g
    refine Eq.trans (congrArg (D.comp (loops e z).symm.toMonoidHom)
      (loops_natural e u a (A g))) ?_
    exact (congrArg D ((loops e z).symm_apply_apply _)).trans (ag g)
  · intro h
    refine Eq.trans (congrArg (D.comp (loops e z).symm.toMonoidHom)
      (loops_natural e v b (B h))) ?_
    exact (congrArg D ((loops e z).symm_apply_apply _)).trans (bh h)

end
end Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
