import Quadrisecants.Windows
import Quadrisecants.CompactPairs

/-!
# Compact open subsets of the ordered pair space

Keep the sets in the ambient parameter plane. Relative openness makes
subtraction preserve compactness and ensures that every component met by
such a set is contained in it.
-/

namespace Quadrisecants.ClopenPairs

open Set Matching EndsOfPairs

variable {Y : Type*} {h : ℝ → Y} {T : Set ℝ} {U V D : Set (ℝ × ℝ)}

structure Blocks (h : ℝ → Y) (T : Set ℝ) (V : Set (ℝ × ℝ)) : Prop where
  sub : V ⊆ pairs h T
  compact : IsCompact V
  openRel : IsOpen ((Subtype.val : pairs h T → ℝ × ℝ) ⁻¹' V)

namespace Blocks

theorem empty : Blocks h T ∅ :=
  ⟨empty_subset _, isCompact_empty, isOpen_empty⟩

theorem union (hu : Blocks h T U) (hv : Blocks h T V) : Blocks h T (U ∪ V) :=
  ⟨union_subset hu.sub hv.sub, hu.compact.union hv.compact, hu.openRel.union hv.openRel⟩

theorem compactRel (hv : Blocks h T V) :
    IsCompact ((Subtype.val : pairs h T → ℝ × ℝ) ⁻¹' V) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hv.sub]
  exact hv.compact

theorem clopen (hv : Blocks h T V) :
    IsClopen ((Subtype.val : pairs h T → ℝ × ℝ) ⁻¹' V) :=
  ⟨hv.compactRel.isClosed, hv.openRel⟩

theorem diff (hu : Blocks h T U) (hv : Blocks h T V) : Blocks h T (U \ V) := by
  have hs : U \ V ⊆ pairs h T := sdiff_subset.trans hu.sub
  refine ⟨hs, ?_, hu.openRel.sdiff hv.clopen.isClosed⟩
  have hk := (hu.compactRel.diff hv.openRel).image continuous_subtype_val
  rwa [← preimage_sdiff, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hs] at hk

theorem components {B : ℝ} (hv : Blocks h (domain B) V) :
    V ⊆ ⋃₀ {C ∈ EndsOfPairs.components h B | IsCompact C} := by
  intro p hp
  have hpair := hv.sub hp
  let q : pairs h (domain B) := ⟨p, hpair⟩
  have hk : IsCompact (connectedComponent q) :=
    hv.compactRel.of_isClosed_subset isClosed_connectedComponent
      (hv.clopen.connectedComponent_subset hp)
  refine ⟨connectedComponentIn (pairs h (domain B)) p,
    ⟨⟨p, hpair, rfl⟩, ?_⟩, mem_connectedComponentIn hpair⟩
  rw [connectedComponentIn_eq_image hpair]
  exact hk.image continuous_subtype_val

end Blocks

/-- With at most two visits, any parameter realizing a value of a pair
already belongs to that pair. -/
theorem saturate (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2) (hd : D ⊆ pairs h T) :
    ∀ q ∈ D, ∀ t ∈ T, h q.1 = h t → t ∈ used D := by
  intro q hq t ht he
  have hf : {q.1, q.2} = {s ∈ T | h s = h q.1} := by
    apply ((finite_singleton q.2).insert q.1).eq_of_subset_of_encard_le
    · exact pair_subset ⟨(hd hq).1.1, rfl⟩ ⟨(hd hq).1.2, (hd hq).2.2.symm⟩
    rw [encard_pair (hd hq).2.1.ne]
    exact htwo _
  exact (pair_subset (show q.1 ∈ used D from .inl (mem_image_of_mem _ hq))
    (show q.2 ∈ used D from .inr (mem_image_of_mem _ hq))) (hf.symm.subset ⟨ht, he.symm⟩)

theorem disjoint_used (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2)
    (hu : U ⊆ pairs h T) (hv : V ⊆ pairs h T) (hd : Disjoint U V) :
    Disjoint (used U) (used V) := by
  have witness {C : Set (ℝ × ℝ)} (hc : C ⊆ pairs h T) {t : ℝ} (ht : t ∈ used C) :
      ∃ q ∈ C, h q.1 = h t := by
    rcases ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨q, hq, rfl⟩
    · exact ⟨q, hq, (hc hq).2.2⟩
  apply Set.disjoint_left.mpr
  intro t htu htv
  obtain ⟨p, hp, ep⟩ := witness hu htu
  obtain ⟨q, hq, eq⟩ := witness hv htv
  have he := unique_pair htwo (hu hp) (hv hq) (ep.trans eq.symm)
  exact Set.disjoint_left.mp hd (he ▸ hp) hq

end Quadrisecants.ClopenPairs
