import Quadrisecants.SlideAtlas
import Quadrisecants.CutLabels

/-! Local group images from geometric slides, without scalar lifts as inputs. -/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace Projective SupportDrop TailEvaluation
noncomputable section

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V)

abbrev ambient (e : O ⊆ U \ L) (o : O) := FundamentalGroup.map (ContinuousMap.inclusion e) o

local notation "f" => restricted (Patch.mapPoint P) (Patch.solid P) O

set_option maxHeartbeats 600000

include m h c s in
theorem images_of_slides (e : O ⊆ U \ L) (hL : IsClosed L) (hO : IsOpen O)
    (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)
    (hi : LocallyIndicable (FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion e) o)))
    {W : Set ↥O} (ow : IsOpen W) (ho : o ∈ W)
    (l : J → PG (1 : FundamentalGroup ↥O o →* ℚ) →ₗ[ℚ] ℚ)
    (A : F.Presentation (CutLabels.rho (ambient e o)) f)
    (C : J → P.Cut O) (clear : ∀ j, (C j).ClearOver W)
    (ext : ∀ j, BasedFrame.Extends o (ContinuousMap.inclusion ((C j).subset e))
      (fun g => l j (Projective.d (1 : FundamentalGroup ↥O o →* ℚ) g))) :
    BasedFrame.Conclusion (ambient e o) (loopImage ho) l := by
  let _ : LocallyPathConnectedSpace (P.Domain O) := (m.open_source s hO).locallyPathConnectedSpace
  have lifts := fun j => F.scalar_of_slides op cv (P.continuous_restriction O)
    ((crossed_d (1 : FundamentalGroup ↥O o →* ℚ)).map (l j))
    (ext j) ((C j).opposite e hL (clear j))
  choose T sec using lifts
  exact m.images h c s F (ambient e o) hi ow ho l A T sec

end
end Quadrisecants.Family.Patch.Moving
