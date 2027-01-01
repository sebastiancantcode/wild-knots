import Quadrisecants.PeriodCharts
import Quadrisecants.SourceAtlas
import Quadrisecants.SecantImages

/-!
# The universal affine presentation from period comparisons

Specialize the coefficient map to the quotient of the free module by
the crossed relations. Its kernel is invariant under all changes of
frame. Thus the source translations obtained from two pullbacks give
the atlas of lifted origins for the universal generator.
-/

namespace Quadrisecants
open Set Projective AffinePeriod CategoryTheory
noncomputable section
set_option maxHeartbeats 500000

namespace Trace.BasedFrame

variable {Y X ι R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyPathConnectedSpace Y] {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  [Ring R] [Algebra ℚ R] (ρ : FundamentalGroup Y o →* R)
  {f : X → Y} (op : ∀ i, IsOpen (U i)) (cv : ∀ y, ∃ i, y ∈ U i) (hf : Continuous f)

local notation "V" => (FundamentalGroup Y o →₀ R)
local notation "Q" => (rationalMap (Submodule.mkQ (relations ρ)))

omit [LocallyPathConnectedSpace Y] in
/-- This holds even outside the indicated overlap since the change of
frame is given by a scalar in R. -/
theorem presentation_kernel (i j : ι) (y : Y) (v : (Q).ker) :
    Q (F.linear ρ V i j y v.val) = 0 := by
  have hv : (relations ρ).mkQ v.val = 0 := LinearMap.mem_ker.mp v.property
  change (relations ρ).mkQ (ρ (F.change i j y) • v.val) = 0
  rw [map_smul, hv, smul_zero]

/-- Source charts may form an arbitrary open refinement of the full
preimage of every target chart. -/
def presentation_of_source (A : Source f U (F.linear ρ V) Q (F.offset (d ρ))) :
    F.Presentation ρ f :=
  A.atlas hf (F.linear_system ρ V op cv)
    (fun i j y _ _ => F.presentation_kernel ρ i j y)

variable [LocallyPathConnectedSpace X] {Z Γ : Type*} [Groupoid Z]
  {D : Transport Z (PG ρ)} {δ : Γ → Deck (rationalMap (relations ρ).mkQ) D}
  (B : Charts δ f U (F.linear ρ (FundamentalGroup Y o →₀ R)) (F.offset (d ρ)))

/-- A comparison for each deck transformation suffices. -/
def presentation_of_comparisons {A : Lift Q D} (C : ∀ a, (δ a).Comparison A) :
    F.Presentation ρ f :=
  F.presentation_of_source ρ op cv hf (B.source (relations ρ).mkQ_surjective C)

variable {I J S : Type*} [AddCommGroup I] [AddCommGroup J] [AddCommGroup S]
  [Module ℚ I] [Module ℚ J] [Module ℚ S] [SMul Γ I]
  {H : Period Z I} {j : S →ₗ[ℚ] I × J}
  {α : S →ₗ[ℚ] (FundamentalGroup Y o →₀ R)} {p : I →ₗ[ℚ] PG ρ}

/-- In particular the comparisons furnished by the homology splitting
solve the source presentation problem. -/
def presentation_of_solution (sol : Solution δ H j α p) : F.Presentation ρ f :=
  F.presentation_of_comparisons ρ op cv hf B sol.compare

end Trace.BasedFrame

namespace Family.Patch.Moving
open Metric Trace

variable {E ι H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V) [Group H] (φ : FundamentalGroup ↥O o →* H)

local notation "f" => restricted (Patch.mapPoint P) (Patch.solid P) O
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)
local notation "Q" => (rationalMap (Submodule.mkQ (relations ρ)))
local notation "L₀" => (BasedFrame.linear F ρ (FundamentalGroup O o →₀ MonoidAlgebra ℚ H))

include m h c s

theorem projective_of_source (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)
    (A : Source f V L₀ Q (F.offset (Projective.d ρ))) :
    Module.Projective (MonoidAlgebra ℚ H) (PG ρ) :=
  m.projective h c s F φ (F.presentation_of_source ρ op cv (m.diagram s).proper.continuous A)

theorem projective_of_comparisons {Z Γ : Type*} [Groupoid Z]
    {D : Transport Z (PG ρ)} {δ : Γ → Deck Q D} (ho : IsOpen O)
    (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)
    (B : Charts δ f V L₀ (F.offset (Projective.d ρ))) {A : Lift Q D} (C : ∀ a, (δ a).Comparison A) :
    Module.Projective (MonoidAlgebra ℚ H) (PG ρ) := by
  let _ := (m.open_source s ho).locallyPathConnectedSpace
  exact m.projective h c s F φ
    (F.presentation_of_comparisons ρ op cv (m.diagram s).proper.continuous B C)

end Family.Patch.Moving
end
end Quadrisecants
