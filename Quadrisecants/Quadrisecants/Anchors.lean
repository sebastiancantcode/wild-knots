import Quadrisecants.ContactInfo
import Mathlib.Topology.Connected.PathConnected

/-!
# Joining four exits off the set of common values

A compact path through the four endpoint images will serve as the
external set in the face test. Its parametrization can repeat values.
-/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S]

theorem through_four {x y z w : S} {U : Set S} (a : JoinedIn U x y)
    (b : JoinedIn U y z) (c : JoinedIn U z w) :
    ∃ p : Path x w, range p ⊆ U ∧ y ∈ range p ∧ z ∈ range p := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  obtain ⟨r,hr⟩ := c
  refine ⟨(p.trans q).trans r,?_⟩
  rw [Path.trans_range,Path.trans_range]
  refine ⟨?_,.inl (.inl p.target_mem_range),.inr r.source_mem_range⟩
  exact union_subset (union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq))
    (range_subset_iff.mpr hr)

variable [T2Space S] {k : ℝ → S} {A B T : Set ℝ}

/-- The entire intersection is parametrized by a compact subset of
one time interval. This is stronger than a description of one component. -/
theorem cross_times (hc : ContinuousOn k T) (htwo : ∀ v, {t ∈ T | k t = v}.encard ≤ 2)
    (ha : IsCompact A) (hb : IsCompact B) (sa : A ⊆ T) (sb : B ⊆ T)
    (hab : ∀ s ∈ A, ∀ t ∈ B, s < t) :
    ∃ D : Set ℝ, IsCompact D ∧ ContinuousOn k D ∧ InjOn k D ∧ k '' D = k '' A ∩ k '' B := by
  let K := k '' A ∩ k '' B
  have hk := (ha.image_of_continuousOn (hc.mono sa)).inter (hb.image_of_continuousOn (hc.mono sb))
  have hd : IsClosed (A ∩ k ⁻¹' K) := (hc.mono sa).preimage_isClosed_of_isClosed ha.isClosed hk.isClosed
  refine ⟨A ∩ k ⁻¹' K,ha.of_isClosed_subset hd inter_subset_left,
    hc.mono (inter_subset_left.trans sa),
    Separator.contact_injective (h := k) (fun _ _ _ _ => Iff.rfl) htwo sa sb hab,?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩
    exact hs.2
  · rintro z hz
    obtain ⟨s,hs,rfl⟩ := hz.1
    exact ⟨_,⟨hs,hz⟩,rfl⟩

end Quadrisecants.Face
