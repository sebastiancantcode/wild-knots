import Quadrisecants.ConeContracts
import Quadrisecants.ConeContractsKernel
import Quadrisecants.LiftedPathsCharts
import Quadrisecants.PeriodPresentation
import Quadrisecants.SlideImages

/-!
# The universal affine presentation on the secant patch

The two clear sides give the sheets of the lifted paths. A lift of
the periods on the kernel of the ambient homomorphism supplies the
comparisons between the sheets. The moving transfer then gives one
crossed lift on the whole group, principal wherever the source
presentation admits a section.
-/

namespace Quadrisecants.Family.Patch
open Set Metric Trace Projective LiftedPaths
noncomputable section
set_option maxHeartbeats 800000

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U O : Set E} {w : Window K} (P : Patch w L U)
  {o : O} {V : ι → Set ↥O} (F : BasedFrame o V) (k : ι) (e : O ⊆ U \ L) (hL : IsClosed L)
  (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)

local notation "f" => restricted (Patch.mapPoint P) (Patch.solid P) O
local notation "Γ" => FundamentalGroup (U \ L : Set E) ((ContinuousMap.inclusion e) o)
local notation "φ" => (Moving.ambient e o)
local notation "ρ" => (CutLabels.rho φ)

def liftedRoutes : Routes F k φ (P.continuous_restriction O) :=
  let hc := P.contracting_cover e hL
  Classical.choice (routes_of_contractions F k (P.continuous_restriction O)
    (ContinuousMap.inclusion e) hc.choose hc.choose_spec.1 hc.choose_spec.2.1 hc.choose_spec.2.2)

variable [LocallyPathConnectedSpace ↥O]

section
variable [LocallyPathConnectedSpace (P.Domain O)]

def presentation_of_lift (B : LiftedPeriods F k φ) : F.Presentation ρ f :=
  F.presentation_of_comparisons ρ op cv (P.continuous_restriction O)
    ((P.liftedRoutes F k e hL).charts (MonoidAlgebra.of ℚ Γ)
      (relations ρ).mkQ (crossed_d ρ) op) B.comparisons

def presentation_of_kernel (B : KernelPeriods φ) : F.Presentation ρ f :=
  P.presentation_of_lift F k e hL op cv (B.lifted F k)

end

variable {P} {ε : ℝ} (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
  (s : O ⊆ ball (0 : E) ε) (hO : IsOpen O)

include m h c s hO F k hL op cv

theorem Moving.projective_of_lift (B : LiftedPeriods F k φ) :
    Module.Projective (MonoidAlgebra ℚ Γ) (PG ρ) := by
  let _ : LocallyPathConnectedSpace (P.Domain O) := (m.open_source s hO).locallyPathConnectedSpace
  exact m.projective h c s F φ (P.presentation_of_lift F k e hL op cv B)

theorem Moving.projective_of_kernel (B : KernelPeriods φ) :
    Module.Projective (MonoidAlgebra ℚ Γ) (PG ρ) :=
  m.projective_of_lift F k e hL op cv h c s hO (B.lifted F k)

theorem Moving.principal_of_lift (B : LiftedPeriods F k φ) :
    letI : LocallyPathConnectedSpace (P.Domain O) := (m.open_source s hO).locallyPathConnectedSpace
    let A := P.presentation_of_lift F k e hL op cv B
    ∃ z : FundamentalGroup ↥O o → FundamentalGroup ↥O o →₀ MonoidAlgebra ℚ Γ,
      Crossed ρ z ∧ (∀ g, (relations ρ).mkQ (z g) = Projective.d ρ g) ∧
      ∀ W : Set ↥O, IsOpen W → ∀ hw : o ∈ W, Nonempty (A.Trivial W) →
        ∃ n, ∀ g ∈ loopImage hw, z g = principal ρ n g := by
  let _ : LocallyPathConnectedSpace (P.Domain O) := (m.open_source s hO).locallyPathConnectedSpace
  let A := P.presentation_of_lift F k e hL op cv B
  exact F.lift_universal ρ (A := A) (m.transfer h c s A)

end
end Quadrisecants.Family.Patch
