import Quadrisecants.Pipeline

/-!
# Opening compact components before folds

The first phase may have infinitely many operations. The second phase can
start on a smaller arc and with entirely different charts and state space.
No fold move is assumed available during the first phase.
-/

noncomputable section

namespace Quadrisecants.Stages

open Set
open Quadrisecants.Families Quadrisecants.Pipeline Quadrisecants.Obstruction
open Quadrisecants.Matching Quadrisecants.EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B c d : ℝ}

/-- An initial identity state and the invariants of an admissible finite history. -/
structure System (γ : ℝ → E) (c : ℝ) (S : Type*) where
  H : S → E ≃ₜ E
  good : S → Prop
  init : S
  start : good init
  id : H init = Homeomorph.refl E
  uc : ∀ s, good s → UniformContinuous (H s).symm
  radius : ∀ s, good s → ∀ t ∈ Icc (-c) c, ‖H s (γ t) - H s (γ 0)‖ = ‖γ t - γ 0‖

/-- Exactly the original noncompact components survive on the tracked arc. -/
def Residual (γ : ℝ → E) (B c : ℝ) (e : E ≃ₜ E) : Prop :=
  rayPairs (e ∘ γ) c = rayPairs γ c \ ⋃₀ compacts γ B

theorem combine {e f : E ≃ₜ E} (hc : c ≤ B) (hd : d ∈ Ioc 0 c)
    (he : Clears γ c (compacts γ B) e)
    (hf : Clears (e ∘ γ) d (reversedFolds γ B) f) :
    Opens γ B := by
  have sub : rayPairs ((e.trans f) ∘ γ) d ⊆ rayPairs γ d := by
    intro p hp
    have h := he.subset (monotone_pairs hd.2 (hf.subset hp))
    exact ⟨hp.1,hp.2.1,h.2.2⟩
  refine ⟨d,⟨hd.1,hd.2.trans hc⟩,(e.trans f).toOpenPartialHomeomorph,
    fun _ _ => mem_univ _,?_,sub,?_⟩
  · intro t ht
    exact (hf.radius t ht).trans (he.radius t (Icc_subset_Icc (neg_le_neg hd.2) hd.2 ht))
  · intro C h
    rcases h with h | h
    · exact (he.avoids C h).mono_left (hf.subset.trans (monotone_pairs hd.2))
    · exact hf.avoids C h

variable [FiniteDimensional ℝ E] {S T : Type*}

theorem compact_phase (hb : 0 < c) (hc : ContinuousOn γ (Icc (-c) c))
    (hi : InjOn γ (Icc (-c) c)) (M : System γ c S)
    (hkeep : ∀ s, M.good s → rayPairs γ c \ ⋃₀ compacts γ B ⊆ rayPairs (M.H s ∘ γ) c)
    (hpatch : ∀ C ∈ compacts γ B, ∃ U : Set (ℝ × ℝ), C ⊆ U ∧
      IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧
      CanOpen γ c M.H M.good U) :
    ∃ e, Clears γ c (compacts γ B) e ∧ Residual γ B c e := by
  let F := {U : Set (ℝ × ℝ) |
    IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧
    CanOpen γ c M.H M.good U}
  have cov : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U := by
    intro C h
    obtain ⟨U,hU,h₁,h₂⟩ := hpatch C h
    exact ⟨U,⟨h₁,h₂⟩,hU⟩
  obtain ⟨G,hG,hct,hcov⟩ := Schedule.select_patches (F := F) (fun _ h => h.1) cov
  obtain ⟨V,hV⟩ := (hct.insert ∅).exists_eq_range (insert_nonempty _ _)
  have step (n : ℕ) : CanOpen γ c M.H M.good (V n) := by
    have hv : V n ∈ insert ∅ G := hV.symm.subset (mem_range_self n)
    rcases mem_insert_iff.mp hv with h | h
    · rw [h]
      exact canOpen_empty _ _ _ _
    · exact (hG h).2
  have cover (C) (hC : C ∈ compacts γ B) (p) (hp : p ∈ C) (_ : p ∈ rayPairs γ c) :
      ∃ n, p ∈ V n := by
    obtain ⟨U,hU,hu⟩ := hcov C hC p hp
    obtain ⟨n,rfl⟩ := hV.subset (mem_insert_of_mem _ hU)
    exact ⟨n,hu⟩
  obtain ⟨e,he,keep⟩ := realize_steps _ hb hc hi M.H M.good M.init M.start M.id
    M.uc M.radius V cover step
  refine ⟨e,he,Subset.antisymm ?_ (fun p h => keep p h.1 fun s hs => hkeep s hs h)⟩
  intro p hp
  refine ⟨he.subset hp,?_⟩
  rintro ⟨C,hC,h⟩
  exact disjoint_left.mp (he.avoids C hC) hp h

/-- After the compact phase the hypothesis only asks for a fold move
on the transformed arc. Each stage opening uses a single original fold,
and the folds are processed without repetitions. -/
theorem flat_two_phases [Nontrivial E] (hb : c ∈ Ioc 0 B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B) (M : System γ c S)
    (hkeep : ∀ s, M.good s → rayPairs γ c \ ⋃₀ compacts γ B ⊆ rayPairs (M.H s ∘ γ) c)
    (hpatch : ∀ C ∈ compacts γ B, ∃ U : Set (ℝ × ℝ), C ⊆ U ∧
      IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧
      CanOpen γ c M.H M.good U)
    (hfold : ∀ e, Clears γ c (compacts γ B) e → Residual γ B c e →
      ∃ d ∈ Ioc 0 c, ∃ N : System (e ∘ γ) d T,
        ∀ C ∈ reversedFolds γ B, CanOpen (e ∘ γ) d N.H N.good C) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  have sub : Icc (-c) c ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hb.2) hb.2
  obtain ⟨e,he,hr⟩ := compact_phase hb.1 (hc.mono sub) (hi.mono sub) M hkeep hpatch
  obtain ⟨d,hd,N,hN⟩ := hfold e he hr
  obtain ⟨V,hV⟩ := FoldCover.reversedFolds_schedule htwo
  have step (n : ℕ) : CanOpen (e ∘ γ) d N.H N.good (V n) := by
    rcases hV.stage n with h | h
    · rw [h]
      exact canOpen_empty _ _ _ _
    · exact hN _ h
  have cover (C) (hC : C ∈ reversedFolds γ B) (p) (hp : p ∈ C)
      (_ : p ∈ rayPairs (e ∘ γ) d) : ∃ n, p ∈ V n := by
    obtain ⟨n,hn,_⟩ := hV.once C hC
    exact ⟨n,hn.symm ▸ hp⟩
  have sub' := (Icc_subset_Icc (neg_le_neg hd.2) hd.2).trans sub
  obtain ⟨f,hf,_⟩ := realize_steps _ hd.1
    (e.continuous.comp_continuousOn (hc.mono sub')) (e.injective.comp_injOn (hi.mono sub'))
    N.H N.good N.init N.start N.id N.uc N.radius V cover step
  exact flat_of_opens (hb.1.trans_le hb.2) hc hi htwo (combine hb.2 hd he hf)

end Quadrisecants.Stages
