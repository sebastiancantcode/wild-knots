import Quadrisecants.Planar
import Quadrisecants.Confined

/-! Run the compact phase on the full arc using only patches for components
confined near the center. On a shorter interval these account for every
compact component that can affect the remaining folds. -/

namespace Quadrisecants.LocalPhase

open Set TopologicalSpace Families Obstruction EndsOfPairs Matching Pipeline Stages

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {γ : ℝ → E} {B b : ℝ} {S : Type*}

theorem flat (hs : Planar.Separates E) (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B) (M : System γ B S)
    (hkeep : ∀ s, M.good s → rayPairs γ B \ ⋃₀ compacts γ B ⊆ rayPairs (M.H s ∘ γ) B)
    (hb : 0 < b)
    (hpatch : ∀ C ∈ compacts γ B, used C ⊆ domain b →
      ∃ U : Set (ℝ × ℝ), C ⊆ U ∧
        IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧
        CanOpen γ B M.H M.good U) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  by_contra hw
  obtain ⟨F,hF,hconf⟩ := confine htwo b
  have hf : F.Finite := finite_of_encard_le_coe (k := 2) hF
  obtain ⟨a,ha,haway⟩ := avoid_finite hB hc hi hw htwo
    (hf.inter_of_left (compacts γ B)) (fun _ h => h.2.1)
  let d := min a b
  have hd : d ∈ Ioo 0 B := ⟨lt_min ha.1 hb,(min_le_left _ _).trans_lt ha.2⟩
  let A := {C ∈ compacts γ B | used C ⊆ domain b}
  have near (C) (hC : C ∈ compacts γ B) (p) (hp : p ∈ C)
      (hr : p ∈ rayPairs γ d) : C ∈ A := by
    have hn : C ∉ F := fun h => disjoint_left.mp (haway C ⟨h,hC⟩)
      (monotone_pairs (min_le_left _ _) hr) hp
    exact ⟨hC,hconf C hC hn ⟨p,hp,monotone_pairs (min_le_right _ _) hr⟩⟩

  -- Second countability selects patches on the relative pair space.
  let trace := fun U : Set (ℝ × ℝ) =>
    (Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U
  let P := {U : Set (ℝ × ℝ) | IsOpen (trace U) ∧ CanOpen γ B M.H M.good U}
  obtain ⟨G,hG,hct,hcov⟩ := isOpen_biUnion_countable P trace (fun _ h => h.1)
  obtain ⟨V,hV⟩ := (hct.insert ∅).exists_eq_range (insert_nonempty _ _)
  have step (n : ℕ) : CanOpen γ B M.H M.good (V n) := by
    have hv : V n ∈ insert ∅ G := hV.symm.subset (mem_range_self n)
    rcases mem_insert_iff.mp hv with h | h
    · rw [h]
      exact canOpen_empty _ _ _ _
    exact (hG h).2
  have cover (C) (hC : C ∈ A) (p) (hp : p ∈ C) (_ : p ∈ rayPairs γ B) :
      ∃ n, p ∈ V n := by
    obtain ⟨U,hU,ho,hu⟩ := hpatch C hC.1 hC.2
    let x : pairs (look γ) (domain B) := ⟨p,component_subset hC.1.1 hp⟩
    have hx : x ∈ ⋃ W ∈ P, trace W := mem_iUnion₂.mpr ⟨U,⟨ho,hu⟩,hU hp⟩
    rw [← hcov] at hx
    obtain ⟨W,hw,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨n,rfl⟩ := hV.subset (mem_insert_of_mem _ hw)
    exact ⟨n,hx'⟩
  obtain ⟨e,he,keep⟩ := realize_steps A hB hc hi M.H M.good M.init M.start M.id
    M.uc M.radius V cover step

  -- Restrict the coincidence relation only after taking the ambient limit.
  have sub : rayPairs (e ∘ γ) d ⊆ rayPairs γ d := by
    intro p hp
    exact ⟨hp.1,(he.subset (monotone_pairs hd.2.le hp)).2⟩
  have clear : Clears γ d (compacts γ B) e := by
    refine ⟨fun t ht => he.radius t (Icc_subset_Icc (neg_le_neg hd.2.le) hd.2.le ht),sub,?_⟩
    intro C hC
    exact disjoint_left.mpr fun p hp hm =>
      disjoint_left.mp (he.avoids C (near C hC p hm (sub hp))) (monotone_pairs hd.2.le hp) hm
  apply hw
  apply Planar.after_compacts hs hd hc hi htwo e clear
  refine Subset.antisymm ?_ ?_
  · intro p hp
    refine ⟨sub hp,?_⟩
    rintro ⟨C,hC,hm⟩
    exact disjoint_left.mp (clear.avoids C hC) hp hm
  · intro p hp
    have hpB := monotone_pairs hd.2.le hp.1
    have hlim := keep p hpB (fun s hs' => hkeep s hs' ⟨hpB,hp.2⟩)
    exact ⟨hp.1.1,hlim.2⟩

end Quadrisecants.LocalPhase
