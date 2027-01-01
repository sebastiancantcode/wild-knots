import Quadrisecants.HeightDetect
import Quadrisecants.Strebel
import Quadrisecants.RestrictTests
import Quadrisecants.ProjectiveLine

/-!
# The height-zero boundary test

Keep only the finitely many coordinates in two rows. At each height,
the ordinary tests and all the nonzero-height boundary coefficients
give a system over the kernel of the height homomorphism.
-/

namespace Quadrisecants.LocalImage

open Rank Projective SupportDrop LaurentMatrix RestrictTests

variable {k H I J : Type*} [Field k] [Group H]

theorem height_rows [Fintype I] (hi : LocallyIndicable H)
    (l : H →* Multiplicative ℤ) (hl : Function.Surjective l)
    (T : I → J → MonoidAlgebra k H) (b X : I → MonoidAlgebra k H)
    (hb : ∀ i, augmentation (b i) = 0)
    (hX : ∑ i, byHeight k l (X i) * byHeight k l (b i) = LaurentPolynomial.T 1 - 1)
    (hA : ∀ u : I → k, (∀ j, ∑ i, u i * augmentation (T i j) = 0) →
      ∃ c : k, ∀ i, u i = c * augmentation (X i))
    (v : I → MonoidAlgebra k H) (hv : ∀ j, ∑ i, v i * T i j = 0)
    (hvb : (∑ i, v i * b i) ∈ heightZero k (fun g => (l g).toAdd)) : v = 0 := by
  classical
  by_contra ne
  obtain ⟨r⟩ := reps_nonempty hl (rowSupport v)
  let D := (rowSupport v).image l
  have hD (g : H) (h : g ∈ rowSupport v) : l g ∈ D := Finset.mem_image_of_mem l h
  exact r.stack_ne_zero D v hD ne
    (row_detects (hi.subgroup l.ker) (r.extraBlocks D T b)
      (r.extraBlocks_detect D T b X hb hX hA) (r.stack D v)
      (r.extraBlocks_zero D v hD T b hv hvb))

theorem height_test (hi : LocallyIndicable H)
    (l : H →* Multiplicative ℤ) (hl : Function.Surjective l)
    (U : J → (I →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] MonoidAlgebra k H)
    (b : (I →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] MonoidAlgebra k H)
    (X : I →₀ MonoidAlgebra k H)
    (hb : ∀ i, augmentation (b (Finsupp.single i 1)) = 0)
    (hX : byHeight k l (b X) = LaurentPolynomial.T 1 - 1)
    (hA : ∀ y : I →₀ k, equations (augmentation (k := k) (P := H)).toRingHom
      (entries U) y = 0 → ∃ c : k, ∀ i, y i = c * augmentation (X i))
    (x : I →₀ MonoidAlgebra k H) (hx : ∀ j, U j x = 0)
    (hxb : b x ∈ heightZero k (fun g => (l g).toAdd)) : x = 0 := by
  classical
  let s := X.support ∪ x.support
  have sX : X.support ⊆ s := Finset.subset_union_left
  have sx : x.support ⊆ s := Finset.subset_union_right
  have hz : (fun i : s => x i) = 0 := by
    refine height_rows hi l hl (block (entries U) s)
      (fun i => b (Finsupp.single (i : I) 1)) (fun i => X i)
      (fun i => hb i) ?_ (restrict_kernel _ U X hA s) _
      (fun j => (eval_entries U x sx j).trans (hx j)) ?_
    · rw [← eval_sum b X sX, map_sum] at hX
      simpa only [map_mul] using hX
    · rw [eval_sum b x sx]
      exact hxb
  apply Finsupp.ext
  intro i
  by_cases h : i ∈ s
  · exact congrFun hz ⟨i, h⟩
  · exact Finsupp.notMem_support_iff.mp (mt (@sx i) h)

end Quadrisecants.LocalImage

