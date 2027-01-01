import Quadrisecants.HeightSlices
import Quadrisecants.LaurentLine

/-!
# Detection with a boundary test away from height zero

Read a stacked scalar row as a Laurent row. The ordinary columns test
each coefficient of its product with the matrix. The extra columns test
all the nonconstant coefficients of the product with the boundary column.
-/

namespace Quadrisecants.SupportDrop

noncomputable section

open Quadrisecants.LaurentMatrix Quadrisecants.Rank

variable {G k I J : Type*} [Group G] [Field k] [Fintype I]
  {l : G →* Multiplicative ℤ} {S : Finset G}

private def exponents (D : Finset (Multiplicative ℤ)) : ↥D ↪ ℤ :=
  ⟨fun i => i.val.toAdd, fun _ _ h => Subtype.ext (Multiplicative.toAdd.injective h)⟩

private theorem Reps.pack_block_coeff (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (T : I → J → MonoidAlgebra k G) (w : I × ↥D → k) (j : J) (n : ℤ) :
    (∑ i, pack (exponents D) (fun i d => w (i, d)) i * byHeight k l (T i j)).coeff n =
      ∑ p, w p * augmentation (r.blocks D T p (j, Multiplicative.ofAdd n)) := by
  rw [← row_apply (fun i j => byHeight k l (T i j)) _ j, pack_row_coeff,
    Fintype.sum_prod_type]
  simp only [r.augment_blocks]
  rfl

private theorem constant_of_coeffs (p : LaurentPolynomial k)
    (hp : ∀ n : ℤ, n ≠ 0 → p.coeff n = 0) : ∃ a : k, p = LaurentPolynomial.C a := by
  refine ⟨p.coeff 0, LaurentPolynomial.ext fun n => ?_⟩
  rw [LaurentPolynomial.C_apply]
  split
  · next h => rw [h]
  · next h => exact hp n h

/-- The augmented block equations detect every row, even when the
ordinary tests alone have a possible one-dimensional augmented kernel. -/
theorem Reps.extraBlocks_detect (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (T : I → J → MonoidAlgebra k G) (b X : I → MonoidAlgebra k G)
    (hb : ∀ i, augmentation (b i) = 0)
    (hX : ∑ i, byHeight k l (X i) * byHeight k l (b i) = LaurentPolynomial.T 1 - 1)
    (hA : ∀ u : I → k, (∀ j, ∑ i, u i * augmentation (T i j) = 0) →
      ∃ c : k, ∀ i, u i = c * augmentation (X i))
    (w : I × ↥D → k)
    (hw : ∀ q, ∑ p, w p * augmentation (r.extraBlocks D T b p q) = 0) :
    w = 0 := by
  have hz : pack (exponents D) (fun i d => w (i, d)) = 0 := by
    refine LaurentLine.test (fun i j => byHeight k l (T i j))
      (fun i => byHeight k l (b i)) (fun i => byHeight k l (X i)) ?_ hX ?_ _ ?_ ?_
    · simpa only [atOne_byHeight] using hb
    · simpa only [atOne_byHeight] using hA
    · intro j
      apply LaurentPolynomial.ext
      intro n
      exact (r.pack_block_coeff D T w j n).trans (hw (.inl (j, Multiplicative.ofAdd n)))
    · apply constant_of_coeffs
      intro n hn
      have hne : Multiplicative.ofAdd n ≠ (1 : Multiplicative ℤ) :=
        fun h => hn (congrArg Multiplicative.toAdd h)
      exact (r.pack_block_coeff D (fun i (_ : Unit) => b i) w () n).trans
        (hw (.inr ⟨Multiplicative.ofAdd n, hne⟩))
  funext p
  have he := pack_coeff (exponents D) (fun i d => w (i, d)) p.1 p.2
  rw [hz] at he
  exact he.symm

end

end Quadrisecants.SupportDrop
