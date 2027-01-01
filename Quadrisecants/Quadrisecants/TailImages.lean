import Quadrisecants.TailRestriction
import Quadrisecants.EvaluationHeight

/-! Local fundamental group images using a family of three linear
heights. Tails are indexed by exterior parameters, with the reference
endpoint omitted on each side. -/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace Projective SupportDrop TailEvaluation Faces
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U B : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    (s : B \ L ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥(B \ L)] {o : ↥(B \ L)} {V : ι → Set ↥(B \ L)}
    (F : BasedFrame o V) (M : P.Faces B) (A : ParamArc L) (hB : B ⊆ U)
    (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)
    (ob : IsOpen B)
    (hi : LocallyIndicable (FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion (box_sub hB)) o)))
    {W : Set ↥(B \ L)} (ow : IsOpen W) (ho : o ∈ W)
    (clear : ∀ q, (M.tailCut A q).ClearOver W)
    (D : PG (rational o) →ₗ[ℚ] (↥(A.exterior B) → ℚ))
    (lift : F.Presentation (CutLabels.rho (ambient (box_sub hB) o))
      (restricted (Patch.mapPoint P) (Patch.solid P) (B \ L)))
    {a b : A.exterior B}

set_option maxHeartbeats 800000

include m h c s op cv ob hi ow ho clear lift

theorem images_of_tails (ends : Ends A U a b)
    (nat : ∀ j : Tails A.p a b, M.Restricts A hB D j.val) :
    BasedFrame.Conclusion (ambient (box_sub hB) o) (loopImage ho) (periods A.p a b D) :=
  m.images_of_slides h c s F (box_sub hB) A.closed (ob.sdiff A.closed) op cv hi ow ho
    (periods A.p a b D) lift (fun j => M.tailCut A j.val) (fun j => clear j.val)
    (fun j => M.extends_period A hB D ends j (nat j))

theorem endpoint_of_tails (ep : A.p = A.a) (right : b.val = A.b) (out : A.k b ∉ U)
    (inj : Function.Injective ((normalize b).comp D))
    (nat : ∀ j : Tails A.p b b, M.Restricts A hB D j.val) :
    (loopImage ho).map (ambient (box_sub hB) o) = ⊥ := by
  have gt (q : A.exterior B) : A.p < q.val :=
    lt_of_le_of_ne (ep.symm ▸ q.property.1.1)
      (fun e => A.missing M.zero_mem (e.symm ▸ q.property))
  have ends : Ends A U b b := by
    intro q
    simp only [gt q, ite_true]
    exact ⟨right, out⟩
  exact (m.images_of_tails h c s F M A hB op cv ob hi ow ho clear D lift ends nat).1
    (rank_endpoint D gt inj)

theorem interior_of_tails (left : a.val = A.a) (right : b.val = A.b)
    (outside : A.k a ∉ U ∧ A.k b ∉ U)
    (inj : Function.Injective ((normalize a).comp D))
    (nat : ∀ j : Tails A.p a b, M.Restricts A hB D j.val)
    (height : FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion (box_sub hB)) o) →*
      Multiplicative ℤ)
    (unit : ∃ g ∈ loopImage ho, (height (ambient (box_sub hB) o g)).toAdd = 1) :
    Function.Bijective (height.comp ((loopImage ho).map (ambient (box_sub hB) o)).subtype) := by
  have ends : Ends A U a b := by
    intro q
    dsimp only
    split
    · exact ⟨right,outside.2⟩
    · exact ⟨left,outside.1⟩
  exact (m.images_of_tails h c s F M A hB op cv ob hi ow ho clear D lift ends nat).2
    (rank_interior D (A.missing M.zero_mem) inj b) height unit

end
end Quadrisecants.Family.Patch.Moving
