import Quadrisecants.TailRegion
import Quadrisecants.SlideImages

/-! Tail periods from restriction of functions modulo constants. -/

namespace Quadrisecants.Family.Patch.Faces
open Set Slides Trace Projective TailEvaluation
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U B : Set E} {w : Window K} {P : Patch w L U} (M : P.Faces B)
    (A : ParamArc L) (hB : B ⊆ U) {o : ↥(B \ L)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_sub (hB : B ⊆ U) : B \ L ⊆ U \ L := fun _ h => ⟨hB h.1, h.2⟩

abbrev cutMap (hB : B ⊆ U) (q : A.exterior B) :=
  ContinuousMap.inclusion ((M.tailCut A q).subset (box_sub hB))

abbrev rational (o : ↥(B \ L)) := (1 : FundamentalGroup ↥(B \ L) o →* ℚ)

/-- The part of natural Alexander duality used on the larger complement.
No representative or additive constant has to be chosen functorially. -/
def Restricts (hB : B ⊆ U) (D : PG (rational o) →ₗ[ℚ] (↥(A.exterior B) → ℚ))
    (q : A.exterior B) : Prop :=
  ∃ u : FundamentalGroup ↥(M.tailCut A q).target (M.cutMap A hB q o) → ↥(M.outside A q) → ℚ,
    (∀ x y, ∃ c, ∀ z, u (x*y) z = u x z + u y z + c) ∧
    ∀ g, ∃ c, ∀ z, D (Projective.d (rational o) g) (Set.inclusion (M.restricts A hB q) z) =
      u (FundamentalGroup.map (M.cutMap A hB q) o g) z + c

variable {a b : A.exterior B}

def Ends (A : ParamArc L) (U : Set E) {B : Set E} (a b : A.exterior B) : Prop :=
  ∀ q : A.exterior B, let r := if A.p < q.val then b else a; (r.val = if A.p < q.val then A.b else A.a) ∧ A.k r ∉ U

theorem extends_period (D : PG (rational o) →ₗ[ℚ] (↥(A.exterior B) → ℚ))
    (ends : Ends A U a b) (j : Tails A.p a b) (h : M.Restricts A hB D j.val) :
    BasedFrame.Extends o (M.cutMap A hB j.val)
      (fun g => periods A.p a b D j (Projective.d (rational o) g)) := by
  let q := j.val
  let r := if A.p < q.val then b else a
  have hr : r.val ∈ M.outside A q := M.finalPoint A q (ends q).1 (ends q).2
  obtain ⟨u, add, nat⟩ := h
  exact character_of_naturality (FundamentalGroup.map (M.cutMap A hB q) o)
    _ (fun g => D (Projective.d (rational o) g)) u (Set.inclusion (M.restricts A hB q))
    ⟨q.val,M.initial A q⟩ ⟨r.val,hr⟩ (q := q) (r := r) rfl rfl (fun _ => rfl) add nat

end
end Quadrisecants.Family.Patch.Faces
