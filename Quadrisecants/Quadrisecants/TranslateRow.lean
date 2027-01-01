import Quadrisecants.SupportDrop
import Quadrisecants.Support

/-! Normalize the support of a nonzero row in a group-algebra kernel. -/

namespace Quadrisecants.SupportDrop

open MonoidAlgebra Quadrisecants.Rank

variable {G k I J : Type*} [Group G] [Field k] [Fintype I]

theorem rowSupport_nonempty {v : I → MonoidAlgebra k G} (hv : v ≠ 0) :
    (rowSupport v).Nonempty := by
  by_contra h
  apply hv
  funext i
  ext g
  by_contra hg
  exact h ⟨g, (mem_rowSupport v g).mpr ⟨i, hg⟩⟩

/-- Multiplying on the left by the inverse of an occupied group element
preserves the row equations and places the identity in the support. -/
theorem translate_row (T : I → J → MonoidAlgebra k G) (v : I → MonoidAlgebra k G)
    (hv : v ≠ 0) (h : ∀ j, ∑ i, v i * T i j = 0) :
    ∃ w : I → MonoidAlgebra k G, w ≠ 0 ∧ (∀ j, ∑ i, w i * T i j = 0) ∧
      1 ∈ rowSupport w ∧ (rowSupport w).card = (rowSupport v).card := by
  obtain ⟨g, hg⟩ := rowSupport_nonempty hv
  let w : I → MonoidAlgebra k G := fun i ↦ single g⁻¹ 1 * v i
  have supp (x : G) : x ∈ rowSupport w ↔ g * x ∈ rowSupport v := by
    simp only [mem_rowSupport, w, coeff_single_mul_apply, inv_inv, one_mul]
  have h1 : 1 ∈ rowSupport w := (supp 1).mpr (by rwa [mul_one])
  refine ⟨w, ?_, ?_, h1, ?_⟩
  · intro he
    obtain ⟨i, hi⟩ := (mem_rowSupport w 1).mp h1
    exact hi (by rw [he]; rfl)
  · intro j
    simp only [w, mul_assoc, ← Finset.mul_sum, h j, mul_zero]
  · apply Finset.card_bij (fun x _ ↦ g * x)
    · exact fun x hx ↦ (supp x).mp hx
    · exact fun _ _ _ _ he ↦ mul_left_cancel he
    · intro y hy
      exact ⟨g⁻¹ * y, (supp _).mpr (by rwa [mul_inv_cancel_left]), mul_inv_cancel_left g y⟩

/-- An occupied group element cannot be the entire support when the
augmented matrix is injective. -/
theorem exists_other_support (T : I → J → MonoidAlgebra k G)
    (hT : ∀ x : I → k, (∀ j, ∑ i, x i * augmentation (T i j) = 0) → x = 0)
    (v : I → MonoidAlgebra k G) (h : ∀ j, ∑ i, v i * T i j = 0)
    {g : G} (hg : g ∈ rowSupport v) :
    ∃ a ∈ rowSupport v, a ≠ g := by
  have hz : (fun i ↦ augmentation (v i)) = 0 := by
    apply hT
    intro j
    simpa only [map_sum, map_mul, map_zero] using congrArg augmentation (h j)
  obtain ⟨i, hi⟩ := (mem_rowSupport v g).mp hg
  by_contra hn
  have hs : (v i).coeff.support = {g} := by
    ext a
    rw [Finsupp.mem_support_iff, Finset.mem_singleton]
    exact ⟨fun ha ↦ by_contra fun he ↦ hn ⟨a, (mem_rowSupport v a).mpr ⟨i, ha⟩, he⟩,
      fun he ↦ he.symm ▸ hi⟩
  have he : augmentation (v i) = 0 := congrFun hz i
  rw [augmentation_eq_sum, hs, Finset.sum_singleton] at he
  exact hi he

/-- A normalized nonzero kernel row occupies the identity and at least
one other element, with no change in support cardinality. -/
theorem normalize_row (T : I → J → MonoidAlgebra k G)
    (hT : ∀ x : I → k, (∀ j, ∑ i, x i * augmentation (T i j) = 0) → x = 0)
    (v : I → MonoidAlgebra k G) (hv : v ≠ 0) (h : ∀ j, ∑ i, v i * T i j = 0) :
    ∃ w : I → MonoidAlgebra k G, w ≠ 0 ∧ (∀ j, ∑ i, w i * T i j = 0) ∧
      1 ∈ rowSupport w ∧ (rowSupport w).card = (rowSupport v).card ∧
      ∃ g ∈ rowSupport w, g ≠ 1 := by
  obtain ⟨w, hw, he, h1, hc⟩ := translate_row T v hv h
  exact ⟨w, hw, he, h1, hc, exists_other_support T hT w he h1⟩

end Quadrisecants.SupportDrop
