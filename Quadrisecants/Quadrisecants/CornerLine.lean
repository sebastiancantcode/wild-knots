import Quadrisecants.Columns

namespace Quadrisecants.Fiber

open AffineSubspace

/-- Three columns meeting at a point distinct from the two shared
endpoints lie on a single line, irrespective of radial order. -/
theorem corner_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {p q u v y : E} {z t r : ℝ}
    (hm : Local.marked K = ∅) (hp : p ∈ K) (hq : q ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (hpq : p ≠ q) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (huv : u ≠ v) (hyp : y ≠ p) (hyq : y ≠ q)
    (h : Columns.point p q z = y) (h₁ : Columns.point p v t = y)
    (h₂ : Columns.point u q r = y) : False := by
  have h₀ : y ∈ line[ℝ, p, q] := h ▸ Secant.column_mem_line ‖p‖ ‖q‖ z p q
  have h₃ : y ∈ line[ℝ, p, v] := h₁ ▸ Secant.column_mem_line ‖p‖ ‖v‖ t p v
  have h₄ : y ∈ line[ℝ, u, q] := h₂ ▸ Secant.column_mem_line ‖u‖ ‖q‖ r u q
  apply Columns.no_four hm {u, v, p, q}
  · simp [Set.insert_subset_iff, hp, hq, hu, hv]
  · exact Set.ncard_eq_four.mpr
      ⟨u, v, p, q, huv, hpu.symm, hqu.symm, hpv.symm, hqv.symm, hpq, rfl⟩
  apply collinear_insert_insert_of_mem_affineSpan_pair
  · rw [← affineSpan_pair_eq_of_left_mem_of_ne h₀ hyq,
      affineSpan_pair_eq_of_left_mem_of_ne h₄ hyq]
    exact left_mem_affineSpan_pair _ _ _
  · rw [← affineSpan_pair_eq_of_right_mem_of_ne h₀ hyp,
      affineSpan_pair_eq_of_right_mem_of_ne h₃ hyp]
    exact right_mem_affineSpan_pair _ _ _

end Quadrisecants.Fiber
