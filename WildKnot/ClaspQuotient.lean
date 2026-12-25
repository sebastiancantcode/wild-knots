module

public import WildKnot.QuotientObstruction
public import WildKnot.HolonomyClasp
public import WildKnot.TubeLiftPatternWalls
public import WildKnot.ClaspWallPathsCross
public import WildKnot.PathBarClaspCharacter
public import WildKnot.CutComparisonWindow
public import WildKnot.SingularLine

@[expose] public section

/-!
# The clasp obstruction using the actual covering spaces

The epimorphism to the diagram group is obtained by following local
chamber labels around loops. No Wirtinger presentation is assumed.
-/

namespace WildKnot
open Topology Filter Set TubeLift TauCeti
noncomputable section

namespace Clasp

def Wall.epi : Epimorphism :=
  Wall.quotient Wall.grid (fun _ => rfl) rfl Wall.clear_joined Wall.cross_two Wall.cross_six

/-- Every positive cyclic lift has nonzero twisted singular homology,
with either choice of simultaneous sign. -/
theorem lift_nonzero (r : ℕ) [NeZero r] (reverse : Bool) :
    Nontrivial (Wall.epi.total r reverse).H₁ :=
  Wall.epi.totalNonzero r reverse

variable {X : System} {θ : ℕ → Framing}

/-- Conditional separation for a specified limit and every parametrization
of the round image. The hypotheses concern the completed complement theory
and its comparison maps, including their peripheral coefficients. -/
theorem separation (C : Candidate θ) (h : Compatible X) (cuts : C.HasRegions Wall.epi X)
    (std : RoundTest X) (L : Curves) (hr : range L = range roundCircle) :
    ¬ Isotopic C.knot L :=
  C.excludes h cuts std L hr

theorem reduction_via_clasp (χ : Framing.Character tube) (h : Compatible X)
    (cuts : (limitKnot (Framing.sequence tube χ)).HasRegions Wall.epi X)
    (std : RoundTest X) : ImageGoal :=
  quotient_obstruction Wall.epi χ h cuts std

end Clasp

/-- A separate route to local acyclicity from a single topological hypothesis. -/
theorem Window.from_duality {K : Curves} (W : Window) {η : ℝ} {r : ℕ}
    (h : W.Fits K η) (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (hd : ∀ n ≤ 2, Cut.AlexanderNaturality n) :
    ∀ᶠ L : Curves in 𝓝 K, IsEmbedding L →
      ∃ D : W.Coordinates L η, ∀ ψ : W.Character L, (D.skeleton ψ r).Acyclic :=
  W.eventually_acyclic_of_lines h hr hη (Cut.singleLine_of_alexander hd)

end
end WildKnot
