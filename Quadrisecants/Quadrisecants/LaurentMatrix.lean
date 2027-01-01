import Quadrisecants.LaurentDescent
import Quadrisecants.LocalImage

/-!
# Injectivity of tests on Laurent rows

Rows act on the left of the matrix. The input has finitely many entries,
but the output may have arbitrarily many tests. Specialization at t = 1
detects injectivity because of descent by t - 1. For a group algebra
mapped to Laurent polynomials by an integral height, specialization is
the usual augmentation. No division of Laurent polynomials by arbitrary
nonzero elements is used.
-/

namespace Quadrisecants.LaurentMatrix

noncomputable section

open Quadrisecants.LaurentDescent Quadrisecants.Rank LaurentPolynomial

universe u v

variable {I : Type u} {J : Type v}

section Rows

variable {R S : Type*} [Ring R] [Ring S] [Fintype I]

/-- Right multiplication of a finite row by a matrix. -/
def row (A : I → J → R) : (I → R) →ₗ[R] (J → R) where
  toFun x j := ∑ i, x i * A i j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem row_apply (A : I → J → R) (x : I → R) (j : J) :
    row A x j = ∑ i, x i * A i j := rfl

/-- Coefficient change commutes with row multiplication. -/
theorem map_row (f : R →+* S) (A : I → J → R) (x : I → R) (j : J) :
    f (row A x j) = row (fun i j => f (A i j)) (fun i => f (x i)) j := by
  simp only [row_apply, map_sum, map_mul]

/-- Basis entries recover the matrix for a family of linear forms. -/
theorem forms_apply (U : J → (I →₀ R) →ₗ[R] R) (x : I →₀ R) (j : J) :
    U j x = row (entries U) x j := by
  conv_lhs => rw [← Finsupp.sum_single x, map_finsuppSum]
  rw [Finsupp.sum_fintype _ _ (fun i => by simp), row_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [entries, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end Rows

section Laurent

variable {k : Type*} [CommRing k]

/-- Joint injectivity of any family follows if every common solution
specializes to the zero vector. No finiteness of the index sets is required. -/
theorem zero_of_tests
    (U : J → (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] LaurentPolynomial k)
    (hU : ∀ x, (∀ j, U j x = 0) → ∀ i, atOne (x i) = 0)
    (x : I → LaurentPolynomial k) (hx : ∀ j, U j x = 0) : x = 0 := by
  refine kernel_zero (LinearMap.pi U) ?_ (funext hx)
  exact fun v hv => hU v (fun j => congrFun hv j)

variable [Fintype I]

/-- The injectivity test for Laurent matrices, stated in sums. -/
theorem zero_of_atOne (A : I → J → LaurentPolynomial k)
    (hA : ∀ v : I → k, (∀ j, ∑ i, v i * atOne (A i j) = 0) → v = 0)
    (x : I → LaurentPolynomial k) (hx : ∀ j, ∑ i, x i * A i j = 0) : x = 0 := by
  refine kernel_zero (row A) ?_ (funext hx)
  intro v hv
  have he : (fun i => atOne (v i)) = 0 := by
    apply hA
    intro j
    rw [← row_apply (fun i j => atOne (A i j)) (fun i => atOne (v i)),
        ← map_row, hv, Pi.zero_apply, map_zero]
  exact fun i => congrFun he i

/-- Equivalent linear-map formulation. -/
theorem row_injective (A : I → J → LaurentPolynomial k)
    (hA : Function.Injective (row (fun i j => atOne (A i j)))) :
    Function.Injective (row A) := by
  intro x y hxy
  apply sub_eq_zero.mp
  refine zero_of_atOne A ?_ _ ?_
  · intro v hv
    apply hA
    rw [map_zero]
    exact funext hv
  · intro j
    rw [← row_apply, map_sub, hxy, sub_self]
    rfl

end Laurent

section Detection

variable {k R : Type*} [Field k] [Ring R] [Fintype I]

/-- Translate the augmented kernel hypothesis of LocalImage into sums. -/
theorem augmented_zero (ε : R →+* k) (A : I → J → R)
    (hA : (equations ε A).ker = ⊥) (v : I → k)
    (hv : ∀ j, ∑ i, v i * ε (A i j) = 0) : v = 0 := by
  let x := Finsupp.equivFunOnFinite.symm v
  have hx : x ∈ (equations ε A).ker := by
    rw [LinearMap.mem_ker]
    funext j
    rw [equations_apply, Finsupp.sum_fintype _ _ (fun i => zero_mul _)]
    exact hv j
  rw [hA, Submodule.mem_bot] at hx
  exact funext fun i => DFunLike.congr_fun hx i

/-- A matrix over any ring with augmentation factoring through Laurent
polynomials stays injective on Laurent rows after the coefficient change. -/
theorem zero_of_augmented (ε : R →+* k) (f : R →+* LaurentPolynomial k)
    (hf : ∀ r, atOne (f r) = ε r) (A : I → J → R)
    (hA : (equations ε A).ker = ⊥)
    (x : I → LaurentPolynomial k) (hx : ∀ j, ∑ i, x i * f (A i j) = 0) : x = 0 := by
  refine zero_of_atOne (fun i j => f (A i j)) ?_ x hx
  simp only [hf]
  exact augmented_zero ε A hA

/-- Specialization detects injectivity in exactly the form used by
the local image argument. -/
theorem detects_atOne :
    LocalImage.DetectsInjectivity.{u,v} (atOne (k := k)) := by
  intro A B _ _ U hU x hx
  have he : (fun i => x i) = 0 := by
    apply zero_of_atOne (entries U) (augmented_zero atOne _ hU)
    exact fun j => (forms_apply U x j).symm.trans (hx j)
  exact Finsupp.ext fun i => congrFun he i

end Detection

section Stacking

variable {k F : Type*} [CommRing k] [Fintype F]

/-- Package finitely many scalar rows as one Laurent row, using the
specified heights of the rows. -/
def pack (h : F ↪ ℤ) (v : I → F → k) (i : I) : LaurentPolynomial k :=
  ∑ r, AddMonoidAlgebra.single (h r) (v i r)

theorem pack_coeff (h : F ↪ ℤ) (v : I → F → k) (i : I) (r : F) :
    (pack h v i).coeff (h r) = v i r := by
  classical
  rw [pack, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq]
  simp

variable [Fintype I]

/-- The coefficient at height n of the row product is the n-th output
of the stacked scalar matrix, with the input height subtracted. -/
theorem pack_row_coeff (h : F ↪ ℤ) (v : I → F → k)
    (A : I → J → LaurentPolynomial k) (j : J) (n : ℤ) :
    (row A (pack h v) j).coeff n =
      ∑ i, ∑ r, v i r * (A i j).coeff (n - h r) := by
  simp only [row_apply, pack, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single_mul_apply,
    sub_eq_add_neg, add_comm n]

/-- Any finite set of input heights can be used. The output equations
indexed by all heights need no support cutoff. -/
theorem stacked_zero (A : I → J → LaurentPolynomial k)
    (hA : ∀ u : I → k, (∀ j, ∑ i, u i * atOne (A i j) = 0) → u = 0)
    (h : F ↪ ℤ) (v : I → F → k)
    (hv : ∀ j n, ∑ i, ∑ r, v i r * (A i j).coeff (n - h r) = 0) : v = 0 := by
  have hz : pack h v = 0 := by
    apply zero_of_atOne A hA
    intro j
    apply LaurentPolynomial.ext
    intro n
    rw [← row_apply, pack_row_coeff, hv]
    rfl
  funext i r
  rw [← pack_coeff h v i r, hz]
  rfl

end Stacking

section Height

variable {k H : Type*} [Field k] [Group H]

/-- The character taking g to the monomial at the height of g. -/
def monomial (k : Type*) [Field k] (l : H →* Multiplicative ℤ) :
    H →* LaurentPolynomial k where
  toFun g := T (l g).toAdd
  map_one' := by rw [map_one l]; exact T_zero
  map_mul' g h := by rw [map_mul l]; exact T_add _ _

/-- The height specialization of the group algebra. -/
def byHeight (k : Type*) [Field k] (l : H →* Multiplicative ℤ) :
    MonoidAlgebra k H →+* LaurentPolynomial k :=
  (MonoidAlgebra.lift k _ H (monomial k l)).toRingHom

theorem byHeight_single (l : H →* Multiplicative ℤ) (g : H) (a : k) :
    byHeight k l (MonoidAlgebra.single g a) = AddMonoidAlgebra.single (l g).toAdd a := by
  change MonoidAlgebra.lift k _ H (monomial k l) _ = _
  rw [MonoidAlgebra.lift_single, smul_eq_C_mul, single_eq_C_mul_T]
  rfl

/-- Evaluating the height polynomial at t = 1 gives augmentation. -/
theorem atOne_byHeight (l : H →* Multiplicative ℤ) (x : MonoidAlgebra k H) :
    atOne (byHeight k l x) = augmentation x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single g a =>
      rw [byHeight_single, single_eq_C_mul_T, map_mul, atOne_C, atOne_T, mul_one,
        augmentation, MonoidAlgebra.lift_single]
      exact (mul_one a).symm

variable [Fintype I]

/-- On an arbitrary group, injectivity of the augmented matrix implies
injectivity of the matrix over the group ring of integer heights. -/
theorem zero_byHeight (l : H →* Multiplicative ℤ) (A : I → J → MonoidAlgebra k H)
    (hA : (equations (augmentation (k := k) (P := H)).toRingHom A).ker = ⊥)
    (v : I → LaurentPolynomial k)
    (hv : ∀ j, ∑ i, v i * byHeight k l (A i j) = 0) : v = 0 :=
  zero_of_augmented (augmentation (k := k) (P := H)).toRingHom
    (byHeight k l) (atOne_byHeight l) A hA v hv

/-- The stacked height matrix for a family of group-algebra tests.
The premise is precisely the kernel condition in DetectsInjectivity. -/
theorem stacked_byHeight {F : Type*} [Fintype F] (l : H →* Multiplicative ℤ)
    (U : J → (I →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] MonoidAlgebra k H)
    (hU : (equations (augmentation (k := k) (P := H)).toRingHom (entries U)).ker = ⊥)
    (h : F ↪ ℤ) (v : I → F → k)
    (hv : ∀ j n, ∑ i, ∑ r, v i r *
      (byHeight k l (entries U i j)).coeff (n - h r) = 0) : v = 0 := by
  refine stacked_zero (fun i j => byHeight k l (entries U i j)) ?_ h v hv
  simp only [atOne_byHeight]
  exact augmented_zero _ _ hU

end Height

end

end Quadrisecants.LaurentMatrix
