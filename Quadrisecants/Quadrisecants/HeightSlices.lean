import Quadrisecants.SupportDrop
import Quadrisecants.LocalImage

/-!
# The boundary equation at nonzero heights

The ordinary equations contribute a block at every output height.
The boundary column contributes only at nonzero heights, since its
product with the row may be supported on the kernel.
-/

namespace Quadrisecants.SupportDrop

noncomputable section

open LocalImage

variable {G k I J : Type*} [Group G] [Field k]
  {l : G →* Multiplicative ℤ} {S : Finset G}

/-- A group algebra element supported at height zero has vanishing
slices over all other heights. -/
theorem Reps.slice_heightZero (r : Reps l S) {x : MonoidAlgebra k G}
    (hx : x ∈ heightZero k (fun g => (l g).toAdd))
    (j : Multiplicative ℤ) (hj : j ≠ 1) : r.slice j x = 0 := by
  ext n
  rw [r.coeff_slice]
  apply hx
  change (l ((n : G) * r.rep j)).toAdd ≠ 0
  rw [r.height]
  exact fun h => hj (Multiplicative.toAdd.injective h)

/-- The extra column of equations is the height decomposition of a
single product, with its zero-height slice omitted. -/
theorem Reps.stack_heightZero [Fintype I] (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (v : I → MonoidAlgebra k G) (hD : ∀ g ∈ rowSupport v, l g ∈ D)
    (b : I → MonoidAlgebra k G)
    (hb : (∑ i, v i * b i) ∈ heightZero k (fun g => (l g).toAdd))
    (j : Multiplicative ℤ) (hj : j ≠ 1) :
    (∑ p, r.stack D v p * r.slice j (MonoidAlgebra.of k G (r.rep p.2) * b p.1)) = 0 :=
  (r.stack_product D v hD (fun i (_ : Unit) => b i) ((), j)).trans
    (r.slice_heightZero hb j hj)

/-- Adjoin the boundary equations away from height zero to the original
block matrix. -/
def Reps.extraBlocks (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (T : I → J → MonoidAlgebra k G) (b : I → MonoidAlgebra k G) :
    I × ↥D → (J × Multiplicative ℤ) ⊕ {j : Multiplicative ℤ // j ≠ 1} →
      MonoidAlgebra k l.ker :=
  fun p q => Sum.elim (r.blocks D T p)
    (fun j => r.slice j.val (MonoidAlgebra.of k G (r.rep p.2) * b p.1)) q

theorem Reps.extraBlocks_zero [Fintype I] (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (v : I → MonoidAlgebra k G) (hD : ∀ g ∈ rowSupport v, l g ∈ D)
    (T : I → J → MonoidAlgebra k G) (b : I → MonoidAlgebra k G)
    (hT : ∀ j, (∑ i, v i * T i j) = 0)
    (hb : (∑ i, v i * b i) ∈ heightZero k (fun g => (l g).toAdd))
    (j : (J × Multiplicative ℤ) ⊕ {j : Multiplicative ℤ // j ≠ 1}) :
    (∑ p, r.stack D v p * r.extraBlocks D T b p j) = 0 := by
  cases j with
  | inl q => exact (r.stack_product D v hD T q).trans (by rw [hT, map_zero])
  | inr j => exact r.stack_heightZero D v hD b hb j.val j.property

end

end Quadrisecants.SupportDrop
