import Quadrisecants.CannonLocal

/-! A Lebesgue number on the compact set suffices for the uniform
condition. Sets outside its neighborhood fit inside disjoint balls. -/

namespace Quadrisecants.Wild
open Set Metric Trace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E}

theorem uniform_of_local (hc : IsCompact L) (h : ∀ p ∈ L, LocalAbelian L p) :
    UniformAbelian L := by
  intro ε he
  have hs : 0 < ε / 3 := by positivity
  choose r hr inc hi using fun p : L => h p p.property (ε / 3) hs
  have cov : L ⊆ ⋃ p : L, ball p.val (r p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨η,hη,cover⟩ := lebesgue_number_lemma_of_metric hc (fun _ => isOpen_ball) cov
  let δ := min (η / 3) (ε / 3)
  have hδ : 0 < δ := lt_min (by positivity) hs
  have d₁ : δ ≤ η / 3 := min_le_left _ _
  have d₂ : δ ≤ ε / 3 := min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  intro S hS small
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨∅,empty_subset _,fun _ h => h.elim,Subset.rfl,fun x => x.property.elim⟩
  have sub : S ⊆ ball x δ := fun _ hy => mem_ball.mpr (small _ hy _ hx)
  have diameter (z : E) {a : ℝ} (ha : a ≤ ε / 3) : ∀ u ∈ ball z a, ∀ v ∈ ball z a,
      dist u v < ε := by
    intro u hu v hv
    have e := dist_triangle u z v
    rw [dist_comm z v] at e
    linarith [mem_ball.mp hu,mem_ball.mp hv]
  by_cases near : ∃ p ∈ L, dist x p < δ
  · obtain ⟨p,hp,hxp⟩ := near
    obtain ⟨q,hq⟩ := cover p hp
    have sm : S ⊆ ball q.val (r q) \ L := by
      intro y hy
      exact ⟨hq (mem_ball.mpr (by linarith [small _ hy _ hx,dist_triangle y x p])), hS hy⟩
    refine ⟨ball q.val (ε / 3) \ L, fun _ h => h.2, ?_, sm.trans (inc q), ?_⟩
    · exact fun u hu v hv => diameter q.val le_rfl u hu.1 v hv.1
    exact (hi q).mono sm Subset.rfl
  · have free : ball x δ ⊆ Lᶜ := by
      intro y hy hL
      exact near ⟨y,hL, (dist_comm x y).trans_lt (mem_ball.mp hy)⟩
    refine ⟨ball x δ,free, diameter x d₂,sub,?_⟩
    let _ : ContractibleSpace ↥(ball x δ) :=
      (convex_ball x δ).contractibleSpace ⟨x,mem_ball_self hδ⟩
    exact fun _ _ _ => Subsingleton.elim _ _

end
end Quadrisecants.Wild
