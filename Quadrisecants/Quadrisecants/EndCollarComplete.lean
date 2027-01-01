import Quadrisecants.EndCollarAttached
import Quadrisecants.EndCollarRims

/-!
# From dense flat points to flatness of the entire interior

The geometric compactification input concerns a single embedded
compact arc with one or two disjoint chart balls attached at endpoints.
It specifies a compactification with a collared boundary sphere and
identifies the surviving boundary with the surviving rims. The number
and shape of the boundary planes are deduced from the attachment data.
-/

namespace Quadrisecants.EndCollar
open Set Metric Wild Local CutBall
noncomputable section

/-- Missing-boundary and boundary-sphere implications for the cut
complement. The surviving boundary has its original spatial marking. -/
def CompactificationCriterion : Prop :=
  ∀ (f : ℝ → AmbientSphere) (u v : ℝ), u < v → ContinuousOn f (Icc u v) →
    InjOn f (Icc u v) → ∀ (ι : Type) [Finite ι] (K : Set AmbientSphere) (B : ι → CutBall K),
    (∃ i j : ι, ∀ k, k = i ∨ k = j) →
    Pairwise (fun i j => Disjoint (B i).solid (B j).solid) →
    (∀ i, ∃ x ∈ ({f u,f v} : Set AmbientSphere), x ∈ (B i).rim ∧
      (B i).solid ∩ f '' Icc u v = {x}) →
    let M := exterior B \ f '' Icc u v
    FiniteEnds M (TestPair M) → MissingBoundary M (rims B (f '' Icc u v))

theorem CompactificationCriterion.attachments (h : CompactificationCriterion) :
    AttachedCompactification AmbientSphere := by
  intro f u v uv hf hi ι _ K B two sep att M fg
  have model := h f u v uv hf hi ι K B two sep att fg
  apply model_of_rims two sep _ model
  intro i
  obtain ⟨x,_,hx,hit⟩ := att i
  exact ⟨x,hx,hit⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {a b : ℝ}

theorem flat_of_compactification (hd : Module.finrank ℝ E = 3)
    (cannon : CannonCriterion E) (compactify : CompactificationCriterion)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (dense : DenseFlat f a b)
    (regions : ∀ p ∈ f '' Icc a b, ¬ FlatAt (f '' Icc a b) p → FiniteAt (f '' Icc a b) p) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) :=
  flat_of_attachments hd cannon compactify.attachments hab hf hi dense regions

theorem flat_of_boxes [Nontrivial E] (hd : Module.finrank ℝ E = 3)
    (disk : Face.DiskTheorem (sphere (0:E) 1)) (boxes : BoxCondition E)
    (cannon : CannonCriterion E) (compactify : CompactificationCriterion)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hm : marked (f '' Icc a b) = ∅)
    (regions : ∀ p ∈ f '' Icc a b, ¬ FlatAt (f '' Icc a b) p → FiniteAt (f '' Icc a b) p) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) :=
  flat_of_compactification hd cannon compactify hab hf hi
    (fun _ _ hu hv huv => flat_in_every_interval disk hd boxes cannon hf hi hm hu hv huv)
    regions

end
end Quadrisecants.EndCollar
