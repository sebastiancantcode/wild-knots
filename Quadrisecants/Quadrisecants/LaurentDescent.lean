import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Max

/-!
# Descent by the central Laurent factor t - 1

A nonzero Laurent polynomial cannot have preimages under multiplication
by t - 1 to arbitrary depth. Its exponent interval loses one unit of width
per preimage, even if the coefficient ring has zero divisors.
-/

namespace Quadrisecants.LaurentDescent

noncomputable section

open LaurentPolynomial

section Width

variable {R I : Type*} [Ring R]

theorem difference_coeff (y : LaurentPolynomial R) (j : ℤ) :
    ((T 1 - 1) * y).coeff j = y.coeff (j - 1) - y.coeff j := by
  rw [sub_mul, one_mul, T, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_comm (-1 : ℤ) j, sub_eq_add_neg j 1]

/-- A lower support bound is preserved on division, while an upper
bound decreases by one. -/
theorem bound_preimage (y : LaurentPolynomial R) {a b : ℤ}
    (h : ∀ j ∈ ((T 1 - 1) * y).coeff.support, a ≤ j ∧ j ≤ b) :
    ∀ j ∈ y.coeff.support, a ≤ j ∧ j + 1 ≤ b := by
  intro j hj
  have ne : y.coeff.support.Nonempty := ⟨j, hj⟩
  let m := y.coeff.support.min' ne
  let n := y.coeff.support.max' ne
  have hm : m ∈ y.coeff.support := Finset.min'_mem _ _
  have hn : n ∈ y.coeff.support := Finset.max'_mem _ _
  have low (i : ℤ) (hi : i ∈ y.coeff.support) : m ≤ i := Finset.min'_le _ i hi
  have high (i : ℤ) (hi : i ∈ y.coeff.support) : i ≤ n := Finset.le_max' _ i hi
  have hmin : m ∈ ((T 1 - 1) * y).coeff.support := by
    have ha : y.coeff (m - 1) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hi => (show m - 1 < m by omega).not_ge (low _ hi)
    rw [Finsupp.mem_support_iff, difference_coeff, ha, zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.mp hm
  have hmax : n + 1 ∈ ((T 1 - 1) * y).coeff.support := by
    have hb : y.coeff (n + 1) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hi => (show n < n + 1 by omega).not_ge (high _ hi)
    rw [Finsupp.mem_support_iff, difference_coeff, hb, add_sub_cancel_right, sub_zero]
    exact Finsupp.mem_support_iff.mp hn
  exact ⟨(h _ hmin).1.trans (low _ hj), (add_le_add_left (high _ hj) 1).trans (h _ hmax).2⟩

theorem difference_regular {y : LaurentPolynomial R} (h : (T 1 - 1) * y = 0) : y = 0 := by
  have bound : ∀ j ∈ ((T 1 - 1) * y).coeff.support, (0 : ℤ) ≤ j ∧ j ≤ 0 := by
    simp [h]
  apply LaurentPolynomial.ext
  intro j
  change y.coeff j = 0
  exact Finsupp.notMem_support_iff.mp fun hj => by
    have := bound_preimage y bound j hj
    omega

/-- Divisibility within the set is essential. Neither finiteness of I
nor algebraic closure properties of the set are required. -/
theorem zero_of_divisible (S : Set (I → LaurentPolynomial R))
    (hS : ∀ x ∈ S, ∃ y ∈ S, ∀ i, x i = (T 1 - 1) * y i)
    (x : I → LaurentPolynomial R) (hx : x ∈ S) : x = 0 := by
  funext i
  change x i = 0
  by_contra hn
  have ne (z : I → LaurentPolynomial R) (hz : z i ≠ 0) : (z i).coeff.support.Nonempty := by
    by_contra he
    apply hz
    apply LaurentPolynomial.ext
    intro j
    exact Finsupp.notMem_support_iff.mp (fun hj => he ⟨j, hj⟩)
  let P := fun k : ℕ => ∃ z ∈ S, z i ≠ 0 ∧
    ∃ a : ℤ, ∀ j ∈ (z i).coeff.support, a ≤ j ∧ j ≤ a + (k : ℤ)
  have existsBound : ∃ k, P k := by
    let a := (x i).coeff.support.min' (ne x hn)
    let b := (x i).coeff.support.max' (ne x hn)
    refine ⟨(b - a).toNat, x, hx, hn, a, fun j hj => ⟨Finset.min'_le _ _ hj, ?_⟩⟩
    have : j ≤ b := Finset.le_max' _ _ hj
    omega
  classical
  obtain ⟨z, hz, hzi, a, ha⟩ := Nat.find_spec existsBound
  obtain ⟨y, hy, he⟩ := hS z hz
  have hne : y i ≠ 0 := fun he' => hzi (by rw [he, he', mul_zero])
  rw [he i] at ha
  have bound := bound_preimage (y i) ha
  obtain ⟨j, hj⟩ := ne y hne
  have hj' := bound j hj
  have hsmaller : P (Nat.find existsBound - 1) := by
    refine ⟨y, hy, hne, a, fun l hl => ?_⟩
    have := bound l hl
    omega
  have := Nat.find_min' existsBound hsmaller
  omega

end Width

section Specialization

variable {k I J : Type*} [CommRing k]

/-- Specialization at the unit 1. -/
def atOne : LaurentPolynomial k →+* k := eval₂ (RingHom.id k) 1

theorem atOne_C (a : k) : atOne (C a) = a := by
  rw [atOne, eval₂_C]
  rfl

theorem atOne_T (j : ℤ) : atOne (T j : LaurentPolynomial k) = 1 := by
  rw [atOne, eval₂_T, one_zpow, Units.val_one]

theorem factor_atOne {x : LaurentPolynomial k} (h : atOne x = 0) :
    T 1 - 1 ∣ x := by
  obtain ⟨n, p, hp⟩ := exists_T_pow x
  have hz := congrArg atOne hp
  rw [map_mul, h, zero_mul, atOne, eval₂_toLaurent, Polynomial.eval₂_id,
      Units.val_one] at hz
  have hd : Polynomial.X - Polynomial.C (1 : k) ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr hz
  have he := map_dvd Polynomial.toLaurent hd
  rw [map_sub, Polynomial.toLaurent_X, map_one, map_one, hp] at he
  exact (isUnit_T (n : ℤ)).dvd_mul_right.mp he

theorem vector_factor {x : I → LaurentPolynomial k} (hx : ∀ i, atOne (x i) = 0) :
    ∃ y : I → LaurentPolynomial k, x = (T 1 - 1 : LaurentPolynomial k) • y := by
  choose y hy using fun i => factor_atOne (hx i)
  exact ⟨y, funext hy⟩

/-- If the specialized test equations are injective then so are the Laurent
equations. We only require the specialization condition on actual solutions. -/
theorem kernel_zero
    (A : (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] (J → LaurentPolynomial k))
    (hA : ∀ x, A x = 0 → ∀ i, atOne (x i) = 0)
    {x : I → LaurentPolynomial k} (hx : A x = 0) : x = 0 := by
  apply zero_of_divisible {y | A y = 0} _ x hx
  intro v hv
  change A v = 0 at hv
  obtain ⟨w, hw⟩ := vector_factor (hA _ hv)
  refine ⟨w, ?_, fun i => congrFun hw i⟩
  rw [hw, map_smul] at hv
  change A w = 0
  exact funext fun j => difference_regular (congrFun hv j)

/-- The augmented kernel may be a line. If a vector X spanning that line
after specialization has b(X) = t - 1, a vector killed by b cannot
specialize to a nonzero multiple of X(1). -/
theorem kill_line
    (b : (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] LaurentPolynomial k)
    (hb : ∀ z, atOne (b z) = 0)
    {X v : I → LaurentPolynomial k} (hX : b X = T 1 - 1) (hv : b v = 0)
    {c : k} (hc : ∀ i, atOne (v i) = c * atOne (X i)) : c = 0 := by
  have hz : ∀ i, atOne ((v - C c • X) i) = 0 := by
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, atOne_C, hc i, sub_self]
  obtain ⟨w, hw⟩ := vector_factor hz
  have he := congrArg b hw
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hX, hv,
      zero_sub, mul_comm (C c), ← mul_neg] at he
  have hreg : (T 1 - 1) * (-C c - b w) = 0 := by
    rw [mul_sub, he, sub_self]
  have he' := congrArg atOne (sub_eq_zero.mp (difference_regular hreg))
  rw [map_neg, atOne_C, hb, neg_eq_zero] at he'
  exact he'

/-- An arbitrary family of Laurent tests A and one boundary form b.
A constant boundary value first vanishes by specialization. Adjoining b
to A removes the one possible specialized kernel direction, and descent
then gives the vanishing of the entire vector. -/
theorem kernel_zero_of_constant_boundary
    (A : (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] (J → LaurentPolynomial k))
    (b : (I → LaurentPolynomial k) →ₗ[LaurentPolynomial k] LaurentPolynomial k)
    (hb : ∀ z, atOne (b z) = 0)
    (X : I → LaurentPolynomial k) (hX : b X = T 1 - 1)
    (hA : ∀ v, A v = 0 → ∃ c : k, ∀ i, atOne (v i) = c * atOne (X i))
    {x : I → LaurentPolynomial k} (hx : A x = 0) {a : k} (ha : b x = C a) :
    x = 0 := by
  have hz := hb x
  rw [ha, atOne_C] at hz
  rw [hz, map_zero] at ha
  apply zero_of_divisible {z | A z = 0 ∧ b z = 0} _ x ⟨hx, ha⟩
  intro v hv
  obtain ⟨c, hc⟩ := hA _ hv.1
  have hc0 := kill_line b hb hX hv.2 hc
  simp only [hc0, zero_mul] at hc
  obtain ⟨w, rfl⟩ := vector_factor hc
  refine ⟨w, ?_, fun i => rfl⟩
  obtain ⟨hvA, hvb⟩ := hv
  rw [map_smul] at hvA hvb
  exact ⟨funext fun j => difference_regular (congrFun hvA j), difference_regular hvb⟩

end Specialization

end

end Quadrisecants.LaurentDescent
