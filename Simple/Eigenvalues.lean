module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# The two deck eigenvalues and counting layers

Starting with the monic characteristic polynomial of the winding deck
operator, the cokernel of its d-th power minus the chosen longitude scalar
has dimension one exactly when d = r.  This file uses no topological
axioms or facts about a particular link.  It separates the input about
the Alexander module from the linear algebra and Laurent specialization.
-/

namespace WildKnot.Layers
open Module Polynomial
noncomputable section

section LinearAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Two different eigenvalues in dimension two exhaust the eigenspaces.
The second scalar is excluded from the test. -/
private theorem eigen_dimension (f : Module.End F V) {a b c : F}
    (hdim : finrank F V = 2)
    (ha : f.HasEigenvalue a) (hb : f.HasEigenvalue b)
    (hab : a ≠ b) (hbc : b ≠ c) [Decidable (a = c)] :
    finrank F (f.eigenspace c) = if a = c then 1 else 0 := by
  have h₁ : 1 ≤ finrank F (f.eigenspace a) := Submodule.one_le_finrank_iff.mpr ha
  have h₂ : 1 ≤ finrank F (f.eigenspace b) := Submodule.one_le_finrank_iff.mpr hb
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (f.eigenspace a) (f.eigenspace b)
  have hd : Disjoint (f.eigenspace a) (f.eigenspace b) :=
    f.eigenspaces_iSupIndep.pairwiseDisjoint hab
  rw [hd.eq_bot,finrank_bot,add_zero] at hsum
  have hle := (f.eigenspace a ⊔ f.eigenspace b).finrank_le
  split
  · next h => subst c; omega
  · next hac =>
      have htop : f.eigenspace a ⊔ f.eigenspace b = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by omega)
      have disj : Disjoint (f.eigenspace c) (f.eigenspace a ⊔ f.eigenspace b) :=
        (f.eigenspaces_iSupIndep c).mono_right
          (sup_le (le_iSup₂_of_le a hac le_rfl) (le_iSup₂_of_le b hbc le_rfl))
      rw [htop] at disj
      have hbot : f.eigenspace c = ⊥ := by simpa using disj.eq_bot
      rw [hbot,finrank_bot]

/-- The cokernel calculation for any operator with a given quadratic
characteristic polynomial. The d-th powers of the roots must be distinct. -/
theorem coker_of_charpoly (S : Module.End F V) {a b c : F} {d : ℕ}
    (hS : S.charpoly = (X - C a) * (X - C b))
    (hab : a ^ d ≠ b ^ d) (hbc : b ^ d ≠ c) [Decidable (a ^ d = c)] :
    finrank F (V ⧸ LinearMap.range (S ^ d - c • (1 : Module.End F V))) =
      if a ^ d = c then 1 else 0 := by
  have hdim : finrank F V = 2 := by
    rw [← S.charpoly_natDegree,hS,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have ha : S.HasEigenvalue a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,hS]
    simp [IsRoot]
  have hb : S.HasEigenvalue b := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,hS]
    simp [IsRoot]
  have hk := eigen_dimension (S ^ d) hdim (ha.pow d) (hb.pow d) hab hbc
  rw [Module.End.eigenspace_def] at hk
  let f := S ^ d - c • (1 : Module.End F V)
  exact (Nat.add_right_cancel (f.range.finrank_quotient_add_finrank.trans
    ((f.finrank_range_add_finrank_ker.symm).trans (Nat.add_comm _ _)))).trans hk

end LinearAlgebra

abbrev K := LaurentSeries ℚ
open HahnSeries hiding C

/-- Height rises by one under q, by two under h. -/
def q : K := single 1 1
def h : K := q ^ 2
def t : K := (1 - h)⁻¹
def pole : K := (1 - t)⁻¹

theorem h_ne : h ≠ 0 := pow_ne_zero 2 (single_ne_zero one_ne_zero)
theorem h_order : h.order = 2 := by
  rw [h,order_pow,q,order_single one_ne_zero]
  norm_num

theorem one_sub_h_ne : 1 - h ≠ 0 := by
  intro he
  have e := congrArg HahnSeries.order (sub_eq_zero.mp he)
  rw [order_one,h_order] at e
  omega

theorem t_ne : t ≠ 0 := inv_ne_zero one_sub_h_ne

theorem h_eq : h = 1 - t⁻¹ := by
  rw [t,inv_inv,sub_sub_cancel]

theorem pole_order : pole.order = -2 := by
  have e : 1 - t = -h / (1 - h) := by
    unfold t
    field_simp [one_sub_h_ne]
    ring
  have hp : pole ≠ 0 := by
    rw [pole,e]
    exact inv_ne_zero (div_ne_zero (neg_ne_zero.mpr h_ne) one_sub_h_ne)
  have hp' : pole * h = h - 1 := by
    rw [pole,e,inv_div]
    field_simp [h_ne]
    ring
  have ho : (h - 1).order = 0 := by
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      norm_num [h,q,single_pow,coeff_single]
    · rw [sub_eq_add_neg]
      have hz : h + -1 ≠ 0 := by
        rw [← sub_eq_add_neg]
        exact neg_ne_zero.mp (by rw [neg_sub]; exact one_sub_h_ne)
      exact le_trans (by rw [h_order,order_neg,order_one]; norm_num) (min_order_le_order_add hz)
  have H := order_mul hp h_ne
  rw [hp',ho,h_order] at H
  omega

theorem powers_distinct (d r : ℕ) (hr : 0 < r) : pole ^ d ≠ h ^ r := by
  intro e
  have he := congrArg HahnSeries.order e
  rw [order_pow,order_pow,pole_order,h_order] at he
  simp only [nsmul_eq_mul] at he
  omega

theorem h_power_iff (d r : ℕ) : h ^ d = h ^ r ↔ d = r := by
  constructor
  · intro e
    have he := congrArg HahnSeries.order e
    rw [order_pow,order_pow,h_order] at he
    simp only [nsmul_eq_mul] at he
    omega
  · rintro rfl
    rfl

section Counting
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Impose the longitude relation S^d = h^r on winding homology. -/
abbrev Layer (S : Module.End K V) (d r : ℕ) :=
  V ⧸ LinearMap.range (S ^ d - h ^ r • (1 : Module.End K V))

/-- Equation (1), over the Laurent series field of the sliding argument. -/
theorem layer_dimension (S : Module.End K V)
    (hS : S.charpoly = (X - C (1 - t⁻¹)) * (X - C (1 - t)⁻¹))
    {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    finrank K (Layer S d r) = if d = r then 1 else 0 := by
  classical
  rw [← h_eq] at hS
  have H := coker_of_charpoly S hS (powers_distinct d d hd).symm (powers_distinct d r hr)
  simpa only [h_power_iff] using H

/-- The finite direct sum contains exactly one dimension for each layer
whose index matches the test exponent. -/
theorem stack_count (S : Module.End K V)
    (hS : S.charpoly = (X - C (1 - t⁻¹)) * (X - C (1 - t)⁻¹))
    {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    {r : ℕ} (hr : 0 < r) :
    finrank K (DirectSum ι fun i => Layer S (d i) r) =
      (Finset.univ.filter fun i => d i = r).card := by
  rw [Module.finrank_directSum]
  simp only [layer_dimension S hS (hd _) hr,Finset.sum_boole,Nat.cast_id]

end Counting
end
end WildKnot.Layers
