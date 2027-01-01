import Quadrisecants.LaurentMatrix

/-!
# The Laurent tests with one possible augmented kernel direction

A Laurent row on which the tests vanish and whose boundary is constant
must vanish. Only an ordinary dimension estimate over the coefficient
field is needed. The boundary of the distinguished row forces its
specialization to be nonzero.
-/

namespace Quadrisecants.LaurentLine

noncomputable section

open Quadrisecants.LaurentDescent Quadrisecants.LaurentMatrix

variable {k I J : Type*} [Field k] [Fintype I]

/-- The last column of the matrix, viewed as a linear form. -/
def boundary (b : I → LaurentPolynomial k) :
    (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] LaurentPolynomial k :=
  (LinearMap.proj ()).comp (row (fun i (_ : Unit) => b i))

theorem boundary_apply (b x : I → LaurentPolynomial k) :
    boundary b x = ∑ i, x i * b i := rfl

theorem boundary_specializes {b : I → LaurentPolynomial k}
    (hb : ∀ i, atOne (b i) = 0) (z : I → LaurentPolynomial k) :
    atOne (boundary b z) = 0 := by
  simp only [boundary_apply, map_sum, map_mul, hb, mul_zero, Finset.sum_const_zero]

/-- Tests with a prescribed spanning vector of the augmented kernel. -/
theorem test (T : I → J → LaurentPolynomial k) (b X : I → LaurentPolynomial k)
    (hb : ∀ i, atOne (b i) = 0)
    (hX : ∑ i, X i * b i = LaurentPolynomial.T 1 - 1)
    (hA : ∀ u : I → k, (∀ j, ∑ i, u i * atOne (T i j) = 0) →
      ∃ c : k, ∀ i, u i = c * atOne (X i))
    (v : I → LaurentPolynomial k) (hv : ∀ j, ∑ i, v i * T i j = 0)
    (hvb : ∃ c : k, ∑ i, v i * b i = LaurentPolynomial.C c) : v = 0 := by
  obtain ⟨c, hc⟩ := hvb
  refine kernel_zero_of_constant_boundary (row T) (boundary b) (boundary_specializes hb)
    X hX ?_ (x := v) (funext hv) (a := c) hc
  intro y hy
  apply hA (fun i => atOne (y i))
  intro j
  rw [← row_apply (fun i j => atOne (T i j)) (fun i => atOne (y i)),
    ← map_row, hy, Pi.zero_apply, map_zero]

/-- The value t - 1 precludes every coordinate of X vanishing at 1.
Otherwise the zero vector specializes to one times X(1), contradicting
the boundary calculation in kill_line. -/
theorem nonzero_coordinate {b X : I → LaurentPolynomial k}
    (hb : ∀ i, atOne (b i) = 0)
    (hX : ∑ i, X i * b i = LaurentPolynomial.T 1 - 1) :
    ∃ i, atOne (X i) ≠ 0 := by
  by_contra! he
  apply one_ne_zero (α := k)
  apply kill_line (boundary b) (boundary_specializes hb)
    (X := X) hX (v := 0) (map_zero _)
  intro i
  rw [Pi.zero_apply, map_zero, he, mul_zero]

/-- Specialization carries a kernel row to the kernel of the
specialized matrix. -/
theorem specialize_kernel {T : I → J → LaurentPolynomial k}
    {X : I → LaurentPolynomial k} (hT : ∀ j, ∑ i, X i * T i j = 0) :
    (fun i => atOne (X i)) ∈ (row (fun i j => atOne (T i j))).ker := by
  rw [LinearMap.mem_ker]
  funext j
  rw [← map_row, row_apply, hT, map_zero]
  rfl

/-- Tests with the augmented dimension bound in finite row notation. -/
theorem test_of_rank (T : I → J → LaurentPolynomial k) (b X : I → LaurentPolynomial k)
    (hb : ∀ i, atOne (b i) = 0)
    (hX : ∑ i, X i * b i = LaurentPolynomial.T 1 - 1)
    (hT : ∀ j, ∑ i, X i * T i j = 0)
    (hr : Module.rank k (row (fun i j => atOne (T i j))).ker ≤ 1)
    (v : I → LaurentPolynomial k) (hv : ∀ j, ∑ i, v i * T i j = 0)
    (hvb : ∃ c : k, ∑ i, v i * b i = LaurentPolynomial.C c) : v = 0 := by
  refine test T b X hb hX ?_ v hv hvb
  intro u hu
  let W := (row (fun i j => atOne (T i j))).ker
  have hx : (fun i => atOne (X i)) ∈ W := specialize_kernel hT
  have hy : u ∈ W := LinearMap.mem_ker.mpr (funext hu)
  obtain ⟨l, hl⟩ := nonzero_coordinate hb hX
  refine ⟨u l * (atOne (X l))⁻¹, fun i => ?_⟩
  exact Rank.rank_one_submodule_relation W hr (LinearMap.proj l) (LinearMap.proj i)
    _ _ hx hy hl

end

end Quadrisecants.LaurentLine
