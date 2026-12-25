module

public import WildKnot.GraphBridge
public import WildKnot.GraphForget
public import WildKnot.GraphKernel

@[expose] public section

/-!
# The graph inclusion for a periodic neighborhood of a lifted line

Here the absolute complex consists of narrow singular simplices on the
punctured neighborhood. The graph complex is literally its subcomplex
of chains supported in G, by `supported_iff`. The hypothesis on the
unpunctured pair is a geometric deformation with controlled displacement.
No hypothesis of duality, a cut homology computation, or a contraction on
the complement is used.
-/
namespace WildKnot.Cut.GraphBridge
open Set
noncomputable section

variable {η δ : ℝ} {r : ℕ} {L : Data η}

/-- Graph chains in degrees 0, 1 and 2, with the inherited differential. -/
abbrev graphComplex (L : Data η) (r : ℕ) := (quotientMap L r).kernel

/-- The complex on H minus the line, before quotienting by the graph. -/
abbrev punctured (L : Data η) (r : ℕ) := (skeleton L.full r).relative

abbrev graphIncl (L : Data η) (r : ℕ) : MV.Map (graphComplex L r) (punctured L r) :=
  (quotientMap L r).kerIncl

def pairOfCuts (hr : 0 < r) (cuts : (skeleton L r).PowerCuts) :
    GraphPair r (graphComplex L r) (punctured L r) :=
  Deck.Skeleton.kernelPair (A := skeleton L.full r) (D := skeleton L r)
    (quotientMap L r) (drop L r 4).proj drop_commute
    (drop L r 1).surj (drop L r 2).surj (drop L r 3).surj (drop L r 4).surj hr cuts

/-- In the placed model these are ordinary geometric assumptions, all
independent of the behavior of chains in the deleted neighborhood. -/
structure Thin (L : Data η) (r : ℕ) (δ : ℝ) where
  pos : 0 < r
  slack : 0 ≤ δ
  cost : (r : ℝ) * (2*η+δ) ≤ 3/32
  retract : GraphRetract L.H L.G δ
  radius : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d
  inside : range L.line.curve ⊆ interior L.H
  avoids : L.G ⊆ (range L.line.curve)ᶜ

namespace Thin
variable (T : Thin L r δ)

def pair : GraphPair r (graphComplex L r) (punctured L r) :=
  pairOfCuts T.pos (powerCuts T.pos T.slack T.cost
    (of_retract T.retract T.radius T.inside T.avoids))

include T in
theorem inclusion_bijective : Function.Bijective (graphIncl L r).induced :=
  T.pair.bijective

def inclusionEquiv : (graphComplex L r).H₁ ≃ₗ[Coeff] (punctured L r).H₁ :=
  LinearEquiv.ofBijective _ T.inclusion_bijective

theorem inclusion_apply (x : (graphComplex L r).H₁) :
    T.inclusionEquiv x = (graphIncl L r).induced x := rfl

end Thin
end
end WildKnot.Cut.GraphBridge
