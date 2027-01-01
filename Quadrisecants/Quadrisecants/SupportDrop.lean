import Quadrisecants.LaurentMatrix
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Group support reduction for the matrix injectivity argument

For a surjection onto any group H, choose the right representatives
from a fixed finite support wherever possible. In the cyclic application
H is Multiplicative ℤ. Left coefficients stay on the left, so the source
group need not commute.
-/

namespace Quadrisecants.SupportDrop

noncomputable section

open MonoidAlgebra

variable {G H : Type*} [Group G] [Group H] {π : G →* H}

/-- A choice of right representatives that uses members of S at all
occupied heights. -/
structure Reps (π : G →* H) (S : Finset G) where
  rep : H → G
  right : ∀ h, π (rep h) = h
  selected : ∀ g ∈ S, rep (π g) ∈ S

theorem reps_nonempty (hπ : Function.Surjective π) (S : Finset G) :
    Nonempty (Reps π S) := by
  classical
  have h (i : H) : ∃ g, π g = i ∧ ((∃ a ∈ S, π a = i) → g ∈ S) := by
    by_cases hocc : ∃ a ∈ S, π a = i
    · obtain ⟨a, ha, hi⟩ := hocc
      exact ⟨a, hi, fun _ => ha⟩
    · obtain ⟨a, ha⟩ := hπ i
      exact ⟨a, ha, fun h => (hocc h).elim⟩
  choose r hr hsel using h
  exact ⟨r, hr, fun g hg => hsel (π g) ⟨g, hg, rfl⟩⟩

variable {S : Finset G}

/-- Write g = residue(g) * rep(π g). -/
def Reps.residue (r : Reps π S) (g : G) : π.ker :=
  ⟨g * (r.rep (π g))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, r.right, mul_inv_cancel]⟩

theorem Reps.recover (r : Reps π S) (g : G) :
    (r.residue g : G) * r.rep (π g) = g := inv_mul_cancel_right _ _

theorem Reps.residue_rep (r : Reps π S) (h : H) :
    r.residue (r.rep h) = 1 := by
  apply Subtype.ext
  change r.rep h * (r.rep (π (r.rep h)))⁻¹ = 1
  rw [r.right, mul_inv_cancel]

theorem Reps.height (r : Reps π S) (i : H) (n : π.ker) :
    π ((n : G) * r.rep i) = i := by
  rw [map_mul, MonoidHom.mem_ker.mp n.property, one_mul, r.right]

theorem Reps.residue_mul_rep (r : Reps π S) (i : H) (n : π.ker) :
    r.residue ((n : G) * r.rep i) = n := by
  apply Subtype.ext
  change (n : G) * r.rep i * (r.rep (π ((n : G) * r.rep i)))⁻¹ = (n : G)
  rw [r.height, mul_inv_cancel_right]

/-- Two different occupied heights contribute the same residue, namely 1. -/
theorem Reps.card_image_lt [DecidableEq π.ker] (r : Reps π S)
    (h : ∃ a ∈ S, ∃ b ∈ S, π a ≠ π b) : (S.image r.residue).card < S.card := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  apply lt_of_le_of_ne Finset.card_image_le
  intro heq
  have hi := Finset.card_image_iff.mp heq
  have he := hi (r.selected a ha) (r.selected b hb)
    ((r.residue_rep _).trans (r.residue_rep _).symm)
  exact hab (by simpa only [r.right] using congrArg π he)

variable {k I J : Type*} [CommRing k]

/-- The kernel-group coefficient at height i, obtained by reading the
coefficients of the original group algebra on the right coset. -/
def Reps.slice (r : Reps π S) (i : H) : MonoidAlgebra k G →+ MonoidAlgebra k π.ker :=
  comapDomainAddMonoidHom (fun n : π.ker => (n : G) * r.rep i)
    (fun _ _ h => Subtype.ext (mul_right_cancel h))

theorem Reps.coeff_slice (r : Reps π S) (i : H) (x : MonoidAlgebra k G) (n : π.ker) :
    (r.slice i x).coeff n = x.coeff ((n : G) * r.rep i) := rfl

open scoped Classical

/-- Union of the supports of all the entries of a finite row. -/
def rowSupport [Fintype I] (v : I → MonoidAlgebra k G) : Finset G :=
  Finset.univ.biUnion fun a => (v a).coeff.support

omit [Group G] in
theorem mem_rowSupport [Fintype I] (v : I → MonoidAlgebra k G) (g : G) :
    g ∈ rowSupport v ↔ ∃ a, (v a).coeff g ≠ 0 := by
  simp only [rowSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff]

/-- Stack all entries at the specified heights as one finite row. -/
def Reps.stack (r : Reps π S) (D : Finset H) (v : I → MonoidAlgebra k G) :
    I × ↥D → MonoidAlgebra k π.ker :=
  fun p => r.slice p.2 (v p.1)

theorem Reps.stack_support [Fintype I] (r : Reps π S) (D : Finset H)
    (v : I → MonoidAlgebra k G) (hv : rowSupport v ⊆ S) :
    rowSupport (r.stack D v) ⊆ S.image r.residue := by
  intro n hn
  obtain ⟨⟨a,i⟩, ha⟩ := (mem_rowSupport _ _).mp hn
  exact Finset.mem_image.mpr ⟨(n : G) * r.rep i, hv ((mem_rowSupport _ _).mpr ⟨a, ha⟩),
    r.residue_mul_rep _ _⟩

theorem Reps.stack_ne_zero [Fintype I] (r : Reps π S) (D : Finset H)
    (v : I → MonoidAlgebra k G) (hD : ∀ g ∈ rowSupport v, π g ∈ D) (hv : v ≠ 0) :
    r.stack D v ≠ 0 := by
  intro hz
  apply hv
  funext a
  ext g
  by_contra hg
  have hm := hD g ((mem_rowSupport _ _).mpr ⟨a, hg⟩)
  have he := congrFun hz (a, ⟨π g, hm⟩)
  have hc := congrArg (fun x : MonoidAlgebra k π.ker => x.coeff (r.residue g)) he
  change (r.slice (π g) (v a)).coeff (r.residue g) = 0 at hc
  rw [r.coeff_slice, r.recover] at hc
  exact hg hc

theorem Reps.stack_support_lt [Fintype I] (v : I → MonoidAlgebra k G)
    (r : Reps π (rowSupport v)) (D : Finset H)
    (h : ∃ a ∈ rowSupport v, ∃ b ∈ rowSupport v, π a ≠ π b) :
    (rowSupport (r.stack D v)).card < (rowSupport v).card :=
  lt_of_le_of_lt (Finset.card_le_card (r.stack_support D v (Finset.Subset.refl _)))
    (r.card_image_lt h)

/-- Inclusion of the group ring of the kernel. -/
def includeKer (k : Type*) [CommRing k] (π : G →* H) :
    MonoidAlgebra k π.ker →+* MonoidAlgebra k G :=
  mapDomainRingHom k π.ker.subtype

theorem includeKer_single (n : π.ker) (a : k) :
    includeKer k π (single n a) = single (n : G) a :=
  mapDomain_single

theorem Reps.slice_single_same (r : Reps π S) (g : G) (a : k) :
    r.slice (π g) (single g a) = single (r.residue g) a := by
  have hs := comapDomain_single_map (fun n : π.ker => (n : G) * r.rep (π g))
    (fun _ _ h => Subtype.ext (mul_right_cancel h)) (r.residue g) a
  change r.slice (π g) (single ((r.residue g : G) * r.rep (π g)) a) = _ at hs
  rw [r.recover] at hs
  exact hs

theorem Reps.slice_single_other (r : Reps π S) {i : H} {g : G} (h : π g ≠ i) (a : k) :
    r.slice i (single g a) = 0 := by
  apply comapDomain_single_of_notMem_range (f := fun n : π.ker => (n : G) * r.rep i)
  rintro ⟨n, rfl⟩
  exact h (r.height i n)
  exact fun _ _ he => Subtype.ext (mul_right_cancel he)

/-- Every slice commutes with left multiplication by a kernel coefficient. -/
theorem Reps.slice_includeKer_mul (r : Reps π S) (i : H)
    (x : MonoidAlgebra k π.ker) (y : MonoidAlgebra k G) :
    r.slice i (includeKer k π x * y) = x * r.slice i y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [map_add, add_mul, map_add, hx, hz, add_mul]
  | single n a =>
    ext m
    rw [r.coeff_slice, includeKer_single, coeff_single_mul_apply,
      coeff_single_mul_apply, r.coeff_slice]
    change a * y.coeff ((n : G)⁻¹ * ((m : G) * r.rep i)) =
      a * y.coeff ((n : G)⁻¹ * (m : G) * r.rep i)
    rw [mul_assoc]

/-- Decompose one entry over a finite set containing every occupied height. -/
theorem Reps.reassemble (r : Reps π S) (D : Finset H) (x : MonoidAlgebra k G)
    (hD : ∀ g ∈ x.coeff.support, π g ∈ D) :
    (∑ i : D, includeKer k π (r.slice i x) * MonoidAlgebra.of k G (r.rep i)) = x := by
  have h (g : G) (hg : g ∈ x.coeff.support) (a : k) :
      (∑ i : D, includeKer k π (r.slice i (single g a)) *
        MonoidAlgebra.of k G (r.rep i)) = single g a := by
    rw [Fintype.sum_eq_single (⟨π g, hD g hg⟩ : D)]
    · dsimp only
      rw [r.slice_single_same, includeKer_single, MonoidAlgebra.of_apply,
        single_mul_single, r.recover, mul_one]
    · intro j hj
      rw [r.slice_single_other (fun he => hj (Subtype.ext he.symm)), map_zero, zero_mul]
  conv_lhs => arg 2; ext i; rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [← sum_coeff_single x, Finsupp.sum]
  exact Finset.sum_congr rfl fun g hg => h g hg _

/-- Transform the right multiplication matrix using representatives on
the left of each original entry. Input heights are restricted to D. -/
def Reps.blocks (r : Reps π S) (D : Finset H) (T : I → J → MonoidAlgebra k G) :
    I × ↥D → J × H → MonoidAlgebra k π.ker :=
  fun p q => r.slice q.2 (MonoidAlgebra.of k G (r.rep p.2) * T p.1 q.1)

/-- The matrix product of the stacked row and the new blocks gives
the slices of the old product in every output height. -/
theorem Reps.stack_product [Fintype I] (r : Reps π S) (D : Finset H)
    (v : I → MonoidAlgebra k G) (hD : ∀ g ∈ rowSupport v, π g ∈ D)
    (T : I → J → MonoidAlgebra k G) (q : J × H) :
    (∑ p, r.stack D v p * r.blocks D T p q) =
      r.slice q.2 (∑ i, v i * T i q.1) := by
  rw [Fintype.sum_prod_type, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h (g : G) (hg : g ∈ (v i).coeff.support) : π g ∈ D :=
    hD g ((mem_rowSupport _ _).mpr ⟨i, Finsupp.mem_support_iff.mp hg⟩)
  conv_rhs => rw [← r.reassemble D (v i) h, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc, r.slice_includeKer_mul]
  rfl

section Cyclic

open Quadrisecants.LaurentMatrix Quadrisecants.Rank Quadrisecants.LaurentDescent

variable {l : G →* Multiplicative ℤ} {K : Type*} [Field K]

/-- Summing the kernel coefficients of a slice gives a single coefficient
of the Laurent polynomial induced by the height. -/
theorem Reps.augment_slice (r : Reps l S) (i : Multiplicative ℤ)
    (x : MonoidAlgebra K G) :
    augmentation (r.slice i x) = (byHeight K l x).coeff i.toAdd := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single g a =>
    rw [byHeight_single, AddMonoidAlgebra.coeff_single]
    by_cases he : l g = i
    · subst i
      rw [r.slice_single_same, augmentation, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, smul_eq_mul, mul_one, Finsupp.single_eq_same]
    · rw [r.slice_single_other he, map_zero,
        Finsupp.single_eq_of_ne' (fun h => he (Multiplicative.toAdd.injective h))]

theorem Reps.augment_blocks (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (T : I → J → MonoidAlgebra K G) (p : I × ↥D) (q : J × Multiplicative ℤ) :
    augmentation (r.blocks D T p q) =
    (byHeight K l (T p.1 q.1)).coeff (q.2.toAdd - p.2.val.toAdd) := by
  rw [blocks, r.augment_slice, MonoidAlgebra.of_apply, map_mul, byHeight_single, r.right,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, sub_eq_add_neg, add_comm]

/-- Injectivity after augmentation is preserved in the new system. -/
theorem Reps.blocks_detect [Fintype I] (r : Reps l S) (D : Finset (Multiplicative ℤ))
    (T : I → J → MonoidAlgebra K G)
    (hT : ∀ u : I → K, (∀ j, ∑ i, u i * augmentation (T i j) = 0) → u = 0)
    (w : I × ↥D → K) (hw : ∀ q, ∑ p, w p * augmentation (r.blocks D T p q) = 0) :
    w = 0 := by
  let e : ↥D ↪ ℤ := ⟨fun i => i.val.toAdd,
    fun _ _ h => Subtype.ext (Multiplicative.toAdd.injective h)⟩
  have hz : (fun i d => w (i, d)) = (0 : I → ↥D → K) := by
    refine stacked_zero (fun i j => byHeight K l (T i j)) ?_ e _ ?_
    · simp only [atOne_byHeight]
      exact hT
    · intro j n
      have h := hw (j, Multiplicative.ofAdd n)
      simp only [Fintype.sum_prod_type, r.augment_blocks] at h
      exact h
  funext p
  exact congrFun (congrFun hz p.1) p.2

end Cyclic

end

end Quadrisecants.SupportDrop
