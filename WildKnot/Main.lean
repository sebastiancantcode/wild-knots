module

public import WildKnot.ClaspQuotient
public import WildKnot.FramingClasp
public import WildKnot.SingularSingle

@[expose] public section

/-!
# An embedded limit circle and a conditional obstruction to isotopy

The knot, the nonvanishing theorem for each finite lift, and the uniform
local filling calculation are independent of the three hypotheses of
`nonisotopic`. Constructing all the comparison maps for a single system X
is the remaining problem. In particular this module does not prove Goal.
-/

namespace WildKnot
open Topology Filter TauCeti Set TubeLift
noncomputable section

/-- A geometric input is still required to place a neighborhood of an
arbitrary knot in the solid torus with sufficiently small angular error.
Once such a placement is given, the following assertion requires no
duality assumption, finite triangulation or local flatness hypothesis. -/
theorem Window.uniform_filling {K : Curves} (W : Window) {η : ℝ} {r : ℕ}
    (h : W.Fits K η) (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32) :
    ∀ᶠ L : Curves in 𝓝 K, IsEmbedding L →
      ∃ D : W.Coordinates L η, ∀ ψ : W.Character L, (D.skeleton ψ r).Acyclic :=
  W.eventually_acyclic_of_lines h hr hη Cut.singleLine

namespace Clasp

/-- A choice of scales and degrees from the separation argument, with the
framing determined by the actual meridional character of the pattern. -/
def exampleBranch : Candidate Wall.framing := limitKnot Wall.framing

def knot : Curves := exampleBranch.knot

theorem embedding : IsEmbedding knot := exampleBranch.embedding

theorem winds (i : ℕ) : Winds (exampleBranch.stages i) knot :=
  exampleBranch.winds i

theorem homotopy : roundCircle.HomotopicWith knot (fun L => range L ⊆ start.inner) :=
  exampleBranch.homotopy

/-- The chain groups here are twisted finite singular chains in an actual
cover of the pattern complement. The statement is independent of X. -/
theorem finite_lift (r : ℕ) [NeZero r] (sign : Bool) :
    Nontrivial (Wall.epi.total r sign).H₁ :=
  lift_nonzero r sign

variable {X : System}

/-- The three hypotheses concern the same system of completed complexes.

* `localData` gives local patches and comparison of angular choices.
* `layers` realizes the finite cyclic lift calculations on the knot.
* `round` compares the smooth endpoint to its singular chain model.
-/
theorem nonisotopic (localData : Compatible X)
    (layers : exampleBranch.HasRegions Wall.epi X) (round : RoundTest X)
    (L : Curves) (image : range L = range roundCircle) : ¬ Isotopic knot L :=
  separation exampleBranch localData layers round L image

theorem conditional_goal (localData : Compatible X)
    (layers : exampleBranch.HasRegions Wall.epi X) (round : RoundTest X) : Goal :=
  ⟨knot,embedding,nonisotopic localData layers round _ rfl⟩

end Clasp
end
end WildKnot
