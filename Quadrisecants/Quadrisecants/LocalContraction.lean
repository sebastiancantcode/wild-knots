import Quadrisecants.TailImages
import Quadrisecants.LoopAbelian
import Quadrisecants.PeriodPresentation

/-! Both cases of the local abelianization criterion. The only lift data
refer to the period system upstairs and its deck comparisons. -/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace Projective SupportDrop TailEvaluation Faces AffinePeriod CategoryTheory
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
    {a b : A.exterior B}

local notation "φ" => (ambient (box_sub hB) o)
local notation "ρ" => (CutLabels.rho φ)
local notation "Q" => (rationalMap (Submodule.mkQ (relations ρ)))
local notation "f" => restricted (Patch.mapPoint P) (Patch.solid P) (B \ L)
set_option maxHeartbeats 1200000

include m h c s op cv ob hi ow ho clear

theorem endpoint_contraction {Z Γ : Type*} [Groupoid Z] {T : Transport Z (PG ρ)} {δ : Γ → Deck Q T}
  (R : Charts δ f V
    (F.linear ρ (FundamentalGroup ↥(B \ L) o →₀
      MonoidAlgebra ℚ (FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion (box_sub hB)) o))))
    (F.offset (Projective.d ρ)))
  {lift : Lift Q T} (compare : ∀ γ, (δ γ).Comparison lift)
    (ep : A.p = A.a) (right : b.val = A.b) (out : A.k b ∉ U)
    (inj : Function.Injective ((normalize b).comp D))
    (nat : ∀ j : Tails A.p b b, M.Restricts A hB D j.val) :
    KillsNullHomology ho φ := by
  let _ := (m.open_source s (ob.sdiff A.closed)).locallyPathConnectedSpace
  let P₀ := F.presentation_of_comparisons ρ op cv (P.continuous_restriction _) R compare
  exact kills_of_trivial ho φ
    (m.endpoint_of_tails h c s F M A hB op cv ob hi ow ho clear D P₀ ep right out inj nat)

theorem interior_contraction {Z Γ : Type*} [Groupoid Z] {T : Transport Z (PG ρ)} {δ : Γ → Deck Q T}
  (R : Charts δ f V
    (F.linear ρ (FundamentalGroup ↥(B \ L) o →₀
      MonoidAlgebra ℚ (FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion (box_sub hB)) o))))
    (F.offset (Projective.d ρ)))
  {lift : Lift Q T} (compare : ∀ γ, (δ γ).Comparison lift)
    (left : a.val = A.a) (right : b.val = A.b)
    (outside : A.k a ∉ U ∧ A.k b ∉ U)
    (inj : Function.Injective ((normalize a).comp D))
    (nat : ∀ j : Tails A.p a b, M.Restricts A hB D j.val)
    (height : FundamentalGroup ↥(U \ L) ((ContinuousMap.inclusion (box_sub hB)) o) →* Multiplicative ℤ)
    {C : Set ℝ} {x y : C} (hp : A.p ∉ C) (hx : x.val = A.a) (hy : y.val = A.b)
    (eval : FundamentalGroup ↥W ⟨o, ho⟩ → ↥C → ℤ)
    (onto : ∀ u : LocallyConstant C ℤ, ∃ g, normalize x (eval g) = normalize x ⇑u)
    (natural : ∀ g, (height (φ (FundamentalGroup.map (ContinuousMap.subtypeVal W)
      (Subtype.mk o ho) g))).toAdd = eval g y - eval g x) :
    KillsNullHomology ho φ := by
  let _ := (m.open_source s (ob.sdiff A.closed)).locallyPathConnectedSpace
  let P₀ := F.presentation_of_comparisons ρ op cv (P.continuous_restriction _) R compare
  have hit := unit_height ho φ height hp (hx.trans_le A.base.1)
    (A.base.2.trans_eq hy.symm) eval onto natural
  exact kills_of_height ho φ height
    (m.interior_of_tails h c s F M A hB op cv ob hi ow ho clear D P₀
      left right outside inj nat height hit).1

end
end Quadrisecants.Family.Patch.Moving
