import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Descending a function on a path and adjoining a compact set

The parametrization is a quotient map onto its image, so constancy on
fibers suffices for continuity there even when the path has self-contacts.
-/

namespace Quadrisecants.Face

open Set

theorem descend {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    {α : ℝ → X} {a b : ℝ} {f : ℝ → ℝ} {g : X → ℝ}
    (hk : IsCompact K) (hα : ContinuousOn α (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g K)
    (hfib : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, α x = α y → f x = f y)
    (hagree : ∀ t ∈ Icc a b, α t ∈ K → f t = g (α t)) :
    ∃ F : X → ℝ, ContinuousOn F (α '' Icc a b ∪ K) ∧
      (∀ t ∈ Icc a b, F (α t) = f t) ∧ ∀ z ∈ K, F z = g z := by
  classical
  let F := fun z ↦ if hz : z ∈ α '' Icc a b then f hz.choose else g z
  have path (t) (ht : t ∈ Icc a b) : F (α t) = f t := by
    have hm := mem_image_of_mem α ht
    rw [show F (α t) = f hm.choose from dite_eq_left hm]
    exact hfib _ hm.choose_spec.1 t ht hm.choose_spec.2
  have fixed (z) (hz : z ∈ K) : F z = g z := by
    by_cases hm : z ∈ α '' Icc a b
    · obtain ⟨t, ht, rfl⟩ := hm
      exact (path t ht).trans (hagree t ht hz)
    exact dite_eq_right hm
  have hq : Topology.IsQuotientMap (imageFactorization α (Icc a b)) :=
    .of_surjective_continuous imageFactorization_surjective (hα.domRestrict.subtype_mk _)
  have hF : ContinuousOn F (α '' Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    exact hf.domRestrict.congr fun t ↦ (path t t.2).symm
  exact ⟨F, hF.union_of_isClosed (hg.congr fixed)
    (isCompact_Icc.image_of_continuousOn hα).isClosed hk.isClosed, path, fixed⟩

end Quadrisecants.Face
