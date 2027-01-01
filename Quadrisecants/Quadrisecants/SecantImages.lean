import Quadrisecants.DescentImage
import Quadrisecants.TailTests

/-! From a moving secant box to the two local group conclusions,
given the geometric lifts on its source. -/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace Projective SupportDrop TailEvaluation
noncomputable section

variable {E ι H J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V) [Group H] (φ : FundamentalGroup ↥O o →* H)

local notation "f" => restricted (Patch.mapPoint P) (Patch.solid P) O
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)

set_option maxHeartbeats 500000

include m h c s

theorem projective (A : F.Presentation ρ f) :
    Module.Projective (MonoidAlgebra ℚ H) (PG ρ) :=
  F.projective ρ (A := A) (m.transfer h c s A)

theorem images (hi : LocallyIndicable H) {W : Set ↥O} (op : IsOpen W) (ho : o ∈ W)
    (l : J → PG (1 : FundamentalGroup ↥O o →* ℚ) →ₗ[ℚ] ℚ)
    (A : F.Presentation ρ f)
    (T : ∀ j, F.Scalar φ f (fun g => l j (Projective.d (1 : FundamentalGroup ↥O o →* ℚ) g)))
    (sec : ∀ j, Nonempty ((T j).Trivial W)) :
    BasedFrame.Conclusion φ (loopImage ho) l :=
  F.images φ hi op ho l A (m.transfer h c s A) T (fun j => m.transfer h c s (T j)) sec

/-- The one-sided calculation uses the right endpoint as the reference
on the entire exterior parameter set. -/
theorem endpoint (hi : LocallyIndicable H) {W : Set ↥O} (op : IsOpen W) (ho : o ∈ W)
    {B : Set ℝ} {p : ℝ} {b : B} (D : PG (1 : FundamentalGroup ↥O o →* ℚ) →ₗ[ℚ] (↥B → ℚ))
    (right : ∀ q : B, p < q.val) (inj : Function.Injective ((normalize b).comp D))
    (A : F.Presentation ρ f)
    (T : ∀ j, F.Scalar φ f (fun g => periods p b b D j (Projective.d (1 : FundamentalGroup ↥O o →* ℚ) g)))
    (sec : ∀ j, Nonempty ((T j).Trivial W)) :
    (loopImage ho).map φ = ⊥ :=
  (m.images h c s F φ hi op ho (periods p b b D) A T sec).1 (rank_endpoint D right inj)

/-- The height map is an isomorphism on the local image. -/
theorem interior_image (hi : LocallyIndicable H) {W : Set ↥O} (op : IsOpen W) (ho : o ∈ W)
    {B : Set ℝ} {p : ℝ} {a b : B} (D : PG (1 : FundamentalGroup ↥O o →* ℚ) →ₗ[ℚ] (↥B → ℚ))
    (hp : p ∉ B) (inj : Function.Injective ((normalize a).comp D))
    (A : F.Presentation ρ f)
    (T : ∀ j, F.Scalar φ f (fun g => periods p a b D j (Projective.d (1 : FundamentalGroup ↥O o →* ℚ) g)))
    (sec : ∀ j, Nonempty ((T j).Trivial W))
    (height : H →* Multiplicative ℤ)
    (unit : ∃ g ∈ loopImage ho, (height (φ g)).toAdd = 1) :
    Function.Bijective (height.comp ((loopImage ho).map φ).subtype) :=
  (m.images h c s F φ hi op ho (periods p a b D) A T sec).2 (rank_interior D hp inj b) height unit

end
end Quadrisecants.Family.Patch.Moving
