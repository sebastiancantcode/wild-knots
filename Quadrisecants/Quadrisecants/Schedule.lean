import Quadrisecants.CompactPairs
import Quadrisecants.Families
import Mathlib.Data.Nat.Pairing

/-!
# Scheduling compact patches and reversed folds

Second countability selects a countable family among the supplied
patches, retaining any splitting data attached to them. A pairing
function repeats every selected patch and every reversed fold
arbitrarily late. Empty stages allow for a finite or empty family.
-/

namespace Quadrisecants.Schedule

open Set TopologicalSpace
open Quadrisecants.Families Quadrisecants.Matching Quadrisecants.EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} {F : Set (Set (ℝ × ℝ))}

/-- Select actual patches by applying second countability to their
traces on the ordered pair space. Relative openness suffices here. -/
theorem select_patches
    (hopen : ∀ U ∈ F, IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U) :
    ∃ G ⊆ F, G.Countable ∧ ∀ C ∈ compacts γ B, ∀ p ∈ C, ∃ U ∈ G, p ∈ U := by
  let trace := fun U : Set (ℝ × ℝ) =>
    (Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U
  obtain ⟨G, hGF, hG, he⟩ := isOpen_biUnion_countable F trace hopen
  refine ⟨G, hGF, hG, ?_⟩
  intro C hC p hp
  obtain ⟨U, hU, hu⟩ := hcover C hC
  let x : pairs (look γ) (domain B) := ⟨p, component_subset hC.1 hp⟩
  have hx : x ∈ ⋃ V ∈ F, trace V := mem_iUnion₂.mpr ⟨U, hU, hu hp⟩
  rw [← he] at hx
  obtain ⟨W, hw, hx'⟩ := mem_iUnion₂.mp hx
  exact ⟨W, hw, hx'⟩

/-- Enumerate a countable family with unboundedly many occurrences
of every member. -/
private theorem repeat_family {X : Type*} {S : Set (Set X)} (hs : S.Countable)
    (hne : S.Nonempty) :
    ∃ V : ℕ → Set X, (∀ n, V n ∈ S) ∧
      ∀ U ∈ S, ∀ m : ℕ, ∃ n ≥ m, V n = U := by
  obtain ⟨f, hf⟩ := hs.exists_eq_range hne
  refine ⟨fun n => f (Nat.unpair n).1, ?_, ?_⟩
  · intro n
    exact hf.symm.subset (mem_range_self _)
  · intro U hU m
    obtain ⟨i, hi⟩ := hf.subset hU
    exact ⟨Nat.pair i m, Nat.right_le_pair i m, by simpa only [Nat.unpair_pair] using hi⟩

/-- Every relevant pair is visited arbitrarily late. Every reversed
fold is also visited as a whole, regardless of its size. -/
theorem recurrent_schedule
    (hopen : ∀ U ∈ F, IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U)
    (hfold : (reversedFolds γ B).Countable) :
    ∃ V : ℕ → Set (ℝ × ℝ),
      (∀ n, V n ∈ F ∨ V n ∈ reversedFolds γ B ∨ V n = ∅) ∧
      (∀ C ∈ compacts γ B ∪ reversedFolds γ B, ∀ p ∈ C, ∀ m : ℕ, ∃ n ≥ m, p ∈ V n) ∧
      (∀ C ∈ reversedFolds γ B, ∀ m : ℕ, ∃ n ≥ m, V n = C) ∧
      ∀ i m : ℕ, ∃ n ≥ m, V n = V i := by
  obtain ⟨G, hGF, hg, hG⟩ := select_patches hopen hcover
  have hs : (G ∪ reversedFolds γ B).Countable := hg.union hfold
  obtain ⟨V, hm, hr⟩ := repeat_family (hs.insert ∅) (insert_nonempty _ _)
  refine ⟨V, ?_, ?_, fun C hc => hr C (mem_insert_of_mem _ (.inr hc)),
    fun i => hr _ (hm i)⟩
  · intro n
    rcases hm n with h | h | h
    · exact .inr (.inr h)
    · exact .inl (hGF h)
    · exact .inr (.inl h)
  · intro C hC p hp m
    have hex : ∃ U ∈ G ∪ reversedFolds γ B, p ∈ U := by
      rcases hC with hc | hc
      · obtain ⟨U, hu, hp'⟩ := hG C hc p hp
        exact ⟨U, .inl hu, hp'⟩
      exact ⟨C, .inr hc, hp⟩
    obtain ⟨U, hu, hp'⟩ := hex
    obtain ⟨n, hn, he⟩ := hr U (mem_insert_of_mem _ hu) m
    exact ⟨n, hn, he.symm ▸ hp'⟩

/-- The stage-by-stage cover needed when every splitting persists. -/
theorem schedule
    (hopen : ∀ U ∈ F, IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U)
    (hfold : (reversedFolds γ B).Countable) :
    ∃ V : ℕ → Set (ℝ × ℝ),
      (∀ n, V n ∈ F ∨ V n ∈ reversedFolds γ B ∨ V n = ∅) ∧
      ∀ C ∈ compacts γ B ∪ reversedFolds γ B, ∀ p ∈ C, ∃ n, p ∈ V n := by
  obtain ⟨V, hv, hc, _, _⟩ := recurrent_schedule hopen hcover hfold
  refine ⟨V, hv, ?_⟩
  intro C hC p hp
  obtain ⟨n, _, hn⟩ := hc C hC p hp 0
  exact ⟨n, hn⟩

/-- With relatively clopen patches a single stage contains the entire
component, and such stages occur after every finite initial segment. -/
theorem clopen_schedule
    (hcl : ∀ U ∈ F, IsClopen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U)
    (hfold : (reversedFolds γ B).Countable) :
    ∃ V : ℕ → Set (ℝ × ℝ),
      (∀ n, V n ∈ F ∨ V n ∈ reversedFolds γ B ∨ V n = ∅) ∧
      ∀ C ∈ compacts γ B ∪ reversedFolds γ B, ∀ m : ℕ, ∃ n ≥ m, C ⊆ V n := by
  obtain ⟨V, hv, hc, hf, _⟩ := recurrent_schedule (fun U hu => (hcl U hu).isOpen) hcover hfold
  refine ⟨V, hv, ?_⟩
  intro C hC m
  rcases hC with hk | hr
  · obtain ⟨p, hp, he⟩ := hk.1
    have hpC : p ∈ C := he ▸ mem_connectedComponentIn hp
    obtain ⟨n, hn, hp'⟩ := hc C (.inl hk) p hpC m
    refine ⟨n, hn, ?_⟩
    rcases hv n with hu | hr | he'
    · rw [he, connectedComponentIn_eq_image hp]
      exact image_subset_iff.mpr ((hcl _ hu).connectedComponent_subset hp')
    · obtain ⟨q, _, hq⟩ := hr.1
      rw [he, hq, connectedComponentIn_eq (hq.subset hp')]
    · exact (notMem_empty _ (he'.subset hp')).elim
  · obtain ⟨n, hn, he⟩ := hf C hr m
    exact ⟨n, hn, he.symm.subset⟩

/-- Without any geometric splitting data, the topology of the pair
space still supplies a schedule of compact clopen neighborhoods and
reversed folds. The existence of suitable charts is a separate question. -/
theorem compact_schedule (hc : ContinuousOn (look γ) (domain B)) (htwo : TwoVisits γ B)
    (hfold : (reversedFolds γ B).Countable) :
    ∃ V : ℕ → Set (ℝ × ℝ),
      (∀ n, (V n ⊆ pairs (look γ) (domain B) ∧ IsCompact (V n) ∧
        IsClopen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' V n)) ∨
        V n ∈ reversedFolds γ B ∨ V n = ∅) ∧
      ∀ C ∈ compacts γ B ∪ reversedFolds γ B, ∀ m : ℕ, ∃ n ≥ m, C ⊆ V n := by
  let S := pairs (look γ) (domain B)
  let patches := {U : Set (ℝ × ℝ) | U ⊆ S ∧ IsCompact U ∧
    IsClopen ((Subtype.val : S → ℝ × ℝ) ⁻¹' U)}
  have ho : IsOpen (domain B) := isOpen_Ioo.sdiff isClosed_singleton
  refine clopen_schedule (F := patches) (fun _ hu => hu.2.2) ?_ hfold
  intro C hC
  obtain ⟨p, hp, he⟩ := hC.1
  let x : S := ⟨p, hp⟩
  have heq : C = Subtype.val '' connectedComponent x :=
    he.trans (connectedComponentIn_eq_image hp)
  have hk : IsCompact (connectedComponent x) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, ← heq]
    exact hC.2
  obtain ⟨U, ku, hu, hs⟩ := CompactPairs.compact_neighborhood ho hc htwo x hk
  refine ⟨Subtype.val '' U, ⟨Subtype.coe_image_subset _ _, ku.image continuous_subtype_val, ?_⟩,
    heq.subset.trans (image_mono hs)⟩
  rwa [preimage_image_eq _ Subtype.val_injective]

end Quadrisecants.Schedule
