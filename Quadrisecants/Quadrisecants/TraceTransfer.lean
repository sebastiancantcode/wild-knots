import Quadrisecants.TraceCharts
import Quadrisecants.TraceLocal

/-! Descent of affine lifts by a locally conserved signed trace.
The second conclusion preserves any trivialization over an open set,
even if that set is disconnected. -/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {X Y M N ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
  {μ : ∀ y, Weights (FiberAt f y)}

theorem parallel_mean (hf : IsProperMap f) {O : Set Y} (ho : IsOpen O)
    (hμ : ConservedOn O μ) {p : X → M} (hp : Parallel (f ⁻¹' O) p) :
    Parallel O (mean hf μ p) :=
  isLocallyConstantOn hf μ O ho hμ p hp _ fun _ hy =>
    ⟨onFiber p _,hp.restrict hy,rfl⟩

/-- The chart-level transfer. The data upstairs may be given on any
open cover pulled back from the target. -/
theorem transfer (hf : IsProperMap f) (hμ : ∀ O, IsOpen O → ConservedOn O μ)
    (u : ∀ i, IsOpen (U i)) {b : ι → ι → X → M} (h : Lifts f U g q d b) :
    ∃ a, Lifts id U g q d a ∧ ∀ W, IsOpen W →
      (∃ t, Origin f U g b W t) → ∃ s, Origin id U g a W s := by
  refine ⟨fun i j => mean hf μ (b i j), h.average hf μ (fun i j =>
    parallel_mean hf ((u i).inter (u j)) (hμ _ ((u i).inter (u j))) (h.parallel i j)),?_⟩
  rintro W hw ⟨t,ht⟩
  exact ⟨fun i => mean hf μ (t i),ht.average hf μ h (fun i =>
    parallel_mean hf ((u i).inter hw) (hμ _ ((u i).inter hw)) (ht.parallel i))⟩

end
end Quadrisecants.Trace
