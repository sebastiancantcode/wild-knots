import Quadrisecants.LiftedPathsTransport
import Quadrisecants.CutLabels
import Quadrisecants.AffinePeriodSplit

/-!
# Universal periods on the groupoid of lifted paths

A lift of the loop periods, equivariant under the deck changes, gives
a comparison between the lifted affine transports for each change.
These comparisons need no compatibility between different changes.
-/

namespace Quadrisecants.LiftedPaths
open CategoryTheory Trace Projective AffinePeriod
noncomputable section

variable {Y ι Γ : Type*} [TopologicalSpace Y] {o : Y} {V : ι → Set Y}
  [Group Γ] (F : BasedFrame o V) (k : ι) (φ : FundamentalGroup Y o →* Γ)

local notation "G" => FundamentalGroup Y o
local notation "R" => MonoidAlgebra ℚ Γ
local notation "L" => (MonoidAlgebra.of ℚ Γ)
local notation "ρ" => (CutLabels.rho φ)
local notation "Q" => (rationalMap (Submodule.mkQ (relations ρ)))

abbrev universal := transport F k φ L (crossed_d ρ)

abbrev changes (a : Γ) : Deck Q (universal F k φ) :=
  action F k φ L (relations ρ).mkQ (crossed_d ρ) a

abbrev UniversalLift := Lift Q (universal F k φ)

/-- Only the data on closed lifted paths are needed. -/
structure LiftedPeriods where
  β : Period (Point F k φ) (G →₀ R)
  projects : ∀ {x : Point F k φ} (p : x ⟶ x),
    (relations ρ).mkQ (β.loop p) = (universal F k φ).shift p
  equivariant : ∀ a {x : Point F k φ} (p : x ⟶ x),
    β.loop ((deck F k φ a).map p) = L a • β.loop p

variable {F k φ}
namespace LiftedPeriods

variable (B : LiftedPeriods F k φ)

def lift : UniversalLift F k φ := B.β.lift (fun p => B.projects p) 0

theorem lift_loop {x : Point F k φ} (p : x ⟶ x) :
    B.lift.T.shift p = B.β.loop p := B.β.extend_loop p

def comparisons (a : Γ) : (changes F k φ a).Comparison B.lift :=
  Classical.choice (((changes F k φ a).comparison_iff B.lift (relations ρ).mkQ_surjective).mpr
    (by
      intro x p
      rw [B.lift_loop, B.lift_loop]
      exact B.equivariant a p))

/-- Extract the requisite periods from a lift with comparisons. -/
def of_comparisons (A : UniversalLift F k φ)
    (C : ∀ a, (changes F k φ a).Comparison A) : LiftedPeriods F k φ where
  β := A.T.period
  projects p := A.projects_loop p
  equivariant a _ p :=
    ((changes F k φ a).comparison_iff A (relations ρ).mkQ_surjective).mp ⟨C a⟩ p

variable {I J S : Type*} [AddCommGroup I] [AddCommGroup J] [AddCommGroup S]
  [Module ℚ I] [Module ℚ J] [Module ℚ S] [SMul Γ I]
  {H : Period (Point F k φ) I} {j : S →ₗ[ℚ] I × J}
  {α : S →ₗ[ℚ] (FundamentalGroup Y o →₀ MonoidAlgebra ℚ Γ)} {d : I →ₗ[ℚ] PG (CutLabels.rho φ)}

/-- In particular a homological splitting supplies these periods. -/
def of_solution (sol : Solution (changes F k φ) H j α d) : LiftedPeriods F k φ :=
  of_comparisons sol.A sol.compare

end LiftedPeriods
end
end Quadrisecants.LiftedPaths
