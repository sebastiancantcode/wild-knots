import Quadrisecants.Kernel

/-! Restricting the equations and the boundary to the finite set of
coordinates used by a proposed solution and a distinguished vector. -/

namespace Quadrisecants.RestrictTests

open Quadrisecants.Rank

variable {R k I J : Type*} [Ring R] [Field k]

/-- Evaluate a linear form on any finite set containing the support.
The coordinates multiply on the left, also for noncommutative rings. -/
theorem eval_sum (b : (I →₀ R) →ₗ[R] R) (x : I →₀ R)
    {s : Finset I} (hs : x.support ⊆ s) :
    (∑ i : s, x i * b (Finsupp.single (i : I) 1)) = b x := by
  have he : (∑ i : s, Finsupp.single (i : I) (x i)) = x := by
    exact (Finset.sum_attach s (fun i ↦ Finsupp.single i (x i))).trans
      ((x.sum_of_support_subset hs Finsupp.single (by simp)).symm.trans
        (Finsupp.sum_single x))
  conv_rhs => rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Each test evaluates to the corresponding entry of the row product. -/
theorem eval_entries (U : J → (I →₀ R) →ₗ[R] R) (x : I →₀ R)
    {s : Finset I} (hs : x.support ⊆ s) (j : J) :
    (∑ i : s, x i * block (entries U) s i j) = U j x :=
  eval_sum (U j) x hs

/-- Extending a finite row by zero preserves the augmented equations.
Every solution on a block is a scalar multiple of the restricted row. -/
theorem restrict_kernel (ε : R →+* k) (U : J → (I →₀ R) →ₗ[R] R) (X : I →₀ R)
    (hn : ∀ y : I →₀ k, equations ε (entries U) y = 0 →
      ∃ c : k, ∀ i, y i = c * ε (X i)) (s : Finset I)
    (u : s → k) (hu : ∀ j, ∑ i : s, u i * ε (block (entries U) s i j) = 0) :
    ∃ c : k, ∀ i : s, u i = c * ε (X i) := by
  let y := Finsupp.indicator s (fun i hi ↦ u ⟨i, hi⟩)
  have hy : equations ε (entries U) y = 0 := by
    funext j
    unfold y
    rw [equations_apply,
      Finsupp.sum_indicator_index_eq_sum_attach _ (fun _ _ ↦ zero_mul _)]
    exact hu j
  obtain ⟨c, hc⟩ := hn y hy
  refine ⟨c, fun i ↦ ?_⟩
  exact (Finsupp.indicator_of_mem i.property (fun a ha ↦ u ⟨a, ha⟩)).symm.trans (hc i)

/-- One finite block handles the two kernel vectors and all boundary and
augmented tests simultaneously. The set of output tests may be infinite. -/
theorem finite_tests (ε : R →+* k) (U : J → (I →₀ R) →ₗ[R] R)
    (b : (I →₀ R) →ₗ[R] R) (X x : I →₀ R)
    (hX : ∀ j, U j X = 0) (hx : ∀ j, U j x = 0)
    (hn : ∀ y : I →₀ k, equations ε (entries U) y = 0 →
      ∃ c : k, ∀ i, y i = c * ε (X i)) :
    ∃ s : Finset I, X.support ⊆ s ∧ x.support ⊆ s ∧
      (∀ j, ∑ i : s, X i * block (entries U) s i j = 0) ∧
      (∀ j, ∑ i : s, x i * block (entries U) s i j = 0) ∧
      (∑ i : s, X i * b (Finsupp.single (i : I) 1)) = b X ∧
      (∑ i : s, x i * b (Finsupp.single (i : I) 1)) = b x ∧
      ∀ u : s → k, (∀ j, ∑ i : s, u i * ε (block (entries U) s i j) = 0) →
        ∃ c : k, ∀ i : s, u i = c * ε (X i) := by
  classical
  let s := X.support ∪ x.support
  have sX : X.support ⊆ s := Finset.subset_union_left
  have sx : x.support ⊆ s := Finset.subset_union_right
  exact ⟨s, sX, sx, fun j ↦ (eval_entries U X sX j).trans (hX j),
    fun j ↦ (eval_entries U x sx j).trans (hx j), eval_sum b X sX, eval_sum b x sx,
    restrict_kernel ε U X hn s⟩

end Quadrisecants.RestrictTests
