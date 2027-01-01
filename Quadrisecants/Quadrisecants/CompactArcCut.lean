import Quadrisecants.ArcDuality

/-!
# Local determination on compact subsets of an arc

Only binary cuts with at most one contact are needed. The proof
uses a Lebesgue number in the parameter interval. It permits arbitrary
compact parameter sets, including sets with infinitely many gaps.
-/

namespace Quadrisecants.CompactArc
open Set Metric
noncomputable section

theorem binary_induction {K : Set ℝ} (hk : IsCompact K) (P : Set ℝ → Prop)
    (empty : P ∅)
    (join : ∀ A B, IsCompact A → IsCompact B → A ∪ B ⊆ K →
      (A ∩ B).Subsingleton → P A → P B → P (A ∪ B))
    (small : ∀ x ∈ K, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ A ⊆ K, IsCompact A → A ⊆ U → P A) : P K := by
  choose U op mem test using fun x : K => small x x.property
  have cov : K ⊆ ⋃ x : K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨δ,hδ,cover⟩ := lebesgue_number_lemma_of_metric hk op cov
  have aux (n : ℕ) (a b : ℝ) (bound : b - a < (n + 1 : ℝ) * δ) :
      P (K ∩ Icc a b) := by
    induction n generalizing a b with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul] at bound
      rcases (K ∩ Icc a b).eq_empty_or_nonempty with e | ⟨x,hx⟩
      · rwa [e]
      obtain ⟨q,hq⟩ := cover x hx.1
      apply test q _ inter_subset_left (hk.inter_right isClosed_Icc)
      intro y hy
      apply hq
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hx.2.1,hx.2.2,hy.2.1,hy.2.2]
    | succ n ih =>
      rw [Nat.cast_succ] at bound
      let m := (a+b)/2
      have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le
      have he : K ∩ Icc a b = (K ∩ Icc a m) ∪ (K ∩ Icc m b) := by
        ext x
        simp only [mem_inter_iff,mem_Icc,mem_union]
        dsimp [m]
        grind
      rw [he]
      refine join _ _ (hk.inter_right isClosed_Icc) (hk.inter_right isClosed_Icc)
        (union_subset inter_subset_left inter_subset_left) ?_ (ih a m ?_) (ih m b ?_)
      · intro x hx y hy
        exact (le_antisymm hx.1.2.2 hx.2.2.1).trans (le_antisymm hy.2.2.1 hy.1.2.2)
      · dsimp [m]; linarith
      · dsimp [m]; linarith
  obtain ⟨a,ha⟩ := hk.bddBelow
  obtain ⟨b,hb⟩ := hk.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have h : K ⊆ Icc a b := fun _ hx => ⟨ha hx,hb hx⟩
  have e := aux n a b (by linarith [(div_lt_iff₀ hδ).mp hn])
  rwa [inter_eq_self_of_subset_left h] at e

end
end Quadrisecants.CompactArc
