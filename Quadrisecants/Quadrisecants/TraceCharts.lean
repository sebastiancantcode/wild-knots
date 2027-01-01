import Quadrisecants.TraceMean

/-! Lifting an affine cocycle by averaging the transition functions
of a lift upstairs. An origin on a smaller open set is preserved. -/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {X Y M N ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}

/-- In chart i the coordinate of the j-th origin is b i j, and the
linear change of coordinates from j to i is g i j. Its projection is
the prescribed displacement d i j of the two origins downstairs.
All identities are imposed only on the indicated overlaps. -/
structure Lifts (f : X → Y) (U : ι → Set Y) (g : ι → ι → Y → (M →ₗ[ℚ] M))
    (q : M →ₗ[ℚ] N) (d : ι → ι → Y → N) (b : ι → ι → X → M) : Prop where
  parallel : ∀ i j, Parallel (f ⁻¹' (U i ∩ U j)) (b i j)
  projects : ∀ i j x, f x ∈ U i → f x ∈ U j → q (b i j x) = d i j (f x)
  cocycle : ∀ i j k x, f x ∈ U i → f x ∈ U j → f x ∈ U k →
    b i k x = b i j x + g i j (f x) (b j k x)

structure Origin (f : X → Y) (U : ι → Set Y) (g : ι → ι → Y → (M →ₗ[ℚ] M))
    (b : ι → ι → X → M) (W : Set Y) (t : ι → X → M) : Prop where
  parallel : ∀ i, Parallel (f ⁻¹' (U i ∩ W)) (t i)
  compat : ∀ i j x, f x ∈ U i → f x ∈ U j → f x ∈ W →
    t i x = b i j x + g i j (f x) (t j x)

variable (hf : IsProperMap f) (μ : ∀ y : Y, Weights ↥(f ⁻¹' {y}))
  {b : ι → ι → X → M}

/-- The trace retains the same prescribed translations after applying q.
Local constancy of the means follows separately from conservation. -/
theorem Lifts.average (h : Lifts f U g q d b)
    (par : ∀ i j, Parallel (U i ∩ U j) (mean hf μ (b i j))) :
    Lifts id U g q d (fun i j => mean hf μ (b i j)) := by
  refine ⟨par,?_,?_⟩
  · intro i j y hi hj
    refine mean_lift hf μ q ((h.parallel i j).restrict ⟨hi,hj⟩) ?_
    intro x e
    exact (h.projects i j x (e.symm ▸ hi) (e.symm ▸ hj)).trans (congrArg (d i j) e)
  · intro i j k y hi hj hk
    refine mean_affine hf μ (g i j y) ((h.parallel i k).restrict ⟨hi,hk⟩)
      ((h.parallel i j).restrict ⟨hi,hj⟩) ((h.parallel j k).restrict ⟨hj,hk⟩) ?_
    rintro x rfl
    exact h.cocycle i j k x hi hj hk

theorem Origin.average (h : Lifts f U g q d b) {W : Set Y} {t : ι → X → M}
    (a : Origin f U g b W t)
    (par : ∀ i, Parallel (U i ∩ W) (mean hf μ (t i))) :
    Origin id U g (fun i j => mean hf μ (b i j)) W (fun i => mean hf μ (t i)) := by
  refine ⟨par,?_⟩
  intro i j y hi hj hy
  refine mean_affine hf μ (g i j y) ((a.parallel i).restrict ⟨hi,hy⟩)
    ((h.parallel i j).restrict ⟨hi,hj⟩) ((a.parallel j).restrict ⟨hj,hy⟩) ?_
  rintro x rfl
  exact a.compat i j x hi hj hy

end
end Quadrisecants.Trace
