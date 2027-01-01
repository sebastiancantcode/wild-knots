import Quadrisecants.Families

/-!
# Confining recurrent components to a shorter parameter interval

Each cutoff parameter can occur in at most one component. After excluding
these components, a single pair in the smaller closed square puts both
projection intervals strictly between the cutoffs.
-/

namespace Quadrisecants.Families

open Set EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

theorem confine (htwo : TwoVisits γ B) (b : ℝ) :
    ∃ F : Set (Set (ℝ × ℝ)), F.encard ≤ 2 ∧
      ∀ C ∈ compacts γ B, C ∉ F → (∃ p ∈ C, p ∈ Obstruction.rayPairs γ b) →
        used C ⊆ domain b := by
  let hits (t : ℝ) := {C ∈ compacts γ B | t ∈ used C}
  have count (t : ℝ) : (hits t).encard ≤ 1 := by
    apply encard_le_one_iff_subsingleton.mpr
    intro C hC D hD
    exact eq_of_common_parameter htwo hC.1.1 hD.1.1 hC.2 hD.2
  refine ⟨hits (-b) ∪ hits b, (encard_union_le _ _).trans
    (add_le_add (count (-b)) (count b)), ?_⟩
  rintro C hC hf ⟨p,hp,hb⟩
  have inside {I : Set ℝ} (hi : OrdConnected I) (hs : I ⊆ used C)
      {x : ℝ} (hx : x ∈ I) (hx' : x ∈ Icc (-b) b) : I ⊆ domain b := by
    intro y hy
    refine ⟨⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩,(used_subset hC.1 (hs hy)).2⟩
    · intro he
      exact hf (.inl ⟨hC,hs (hi.out hy hx ⟨he,hx'.1⟩)⟩)
    · intro he
      exact hf (.inr ⟨hC,hs (hi.out hx hy ⟨hx'.2,he⟩)⟩)
  obtain ⟨hl,hr⟩ := Matching.projections (component_connected hC.1).2
  exact union_subset
    (inside hl subset_union_left (mem_image_of_mem Prod.fst hp) hb.1.1.1)
    (inside hr subset_union_right (mem_image_of_mem Prod.snd hp) hb.1.2.1)

end Quadrisecants.Families
