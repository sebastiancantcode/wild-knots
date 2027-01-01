import Quadrisecants.PolygonGroupWeight

/-!
# Coning a finite polygonal cycle

Whenever all the occupied edges can be joined to the same point by
triangles, the chain is a sum of triangle boundaries. This includes
all convex domains, even without an openness hypothesis.
-/

namespace Quadrisecants.PolygonGroup
open Set Finsupp
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem cone_zero (c : Chain E) (hc : boundary c = 0) (o : E)
    (cone : ∀ e, c e ≠ 0 → convexHull ℝ {o,e.1,e.2} ⊆ U) : c ∈ boundaries U := by
  let v := linearCombination ℤ (fun x : E => reduce U (single (o,x) 1))
  let f := reduce U + (v.comp boundary).toAddMonoidHom
  have unit (e : E × E) (he : c e ≠ 0) : f (single e 1) = 0 := by
    obtain ⟨x,y⟩ := e
    have h := (reduce_eq (U := U)
      (single (o,x) 1 + single (x,y) 1) (single (o,y) 1)).mpr (face_mem (cone (x,y) he))
    rw [map_add] at h
    change reduce U (single (x,y) 1) + v (boundary (single (x,y) 1)) = 0
    rw [boundary_single, map_sub]
    simp only [v, linearCombination_single, one_smul]
    rw [← h]
    abel
  have h : f c = 0 := by
    rw [← sum_single c, map_finsuppSum, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro e he
    have eq : single e (c e) = c e • (single e 1 : Chain E) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [eq, map_zsmul, unit _ (mem_support_iff.mp he), smul_zero]
  change reduce U c + v (boundary c) = 0 at h
  rw [hc, map_zero, add_zero] at h
  exact (reduce_zero c).mp h

theorem zero_of_cones
    (cone : ∀ c : cycles U, ∃ o : E, ∀ e, c.val e ≠ 0 → convexHull ℝ {o,e.1,e.2} ⊆ U) :
    Subsingleton ((model E).groups.H U) := by
  have zero (v : (model E).groups.H U) : v = 0 := by
    obtain ⟨c,rfl⟩ := (model E).mk_surjective U v
    obtain ⟨o,h⟩ := cone c
    exact ((model E).mk_zero_iff c).mpr (cone_zero c.val c.property.2 o h)
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem convex_zero (cv : Convex ℝ U) : Subsingleton ((model E).groups.H U) := by
  apply zero_of_cones
  intro c
  rcases U.eq_empty_or_nonempty with h | ⟨o,ho⟩
  · refine ⟨0, fun e he => ?_⟩
    have hx := c.property.1 e he (left_mem_segment ..)
    rw [h] at hx
    exact hx.elim
  · refine ⟨o, fun e he => ?_⟩
    have edge := c.property.1 e he
    exact convexHull_min (insert_subset ho (insert_subset (edge (left_mem_segment ..))
      (singleton_subset_iff.mpr (edge (right_mem_segment ..))))) cv

end
end Quadrisecants.PolygonGroup
