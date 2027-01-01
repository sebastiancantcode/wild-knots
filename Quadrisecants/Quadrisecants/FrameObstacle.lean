import Quadrisecants.Frame
import Mathlib.Analysis.Convex.PathConnected

namespace Quadrisecants.Face

open Set Matching

variable {S : Type*} [TopologicalSpace S] {k : ℝ → S} {T : Set ℝ} {C : Set (ℝ × ℝ)}
  (F : Frame k T C)

/-- Traverse the first path backwards to its initial contact, join that
point to the start of the path in `K`, then traverse all of `K`. -/
theorem Frame.obstacle_path (hc : ContinuousOn k T) :
    ∃ x y : S, ∃ p : Path x y, range p = k '' Icc F.a F.b ∪ F.K := by
  obtain ⟨x, y, p, hp⟩ := F.path
  have ha : k F.a ∈ range p := hp.symm ▸ F.ea
  let _ : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  obtain ⟨q, hq⟩ := (isPathConnected_range p.continuous).joinedIn _ ha _ p.source_mem_range
  have hq' : range q ⊆ range p := range_subset_iff.mpr hq
  let s := Path.segment F.a F.b
  have hs : range s = Icc F.a F.b := (Path.range_segment _ _).trans (segment_eq_Icc F.ab.le)
  let r := s.map' (hc.mono (hs.subset.trans F.left))
  have hr : range r = k '' Icc F.a F.b := by
    change range (k ∘ s) = _
    rw [range_comp, hs]
  refine ⟨k F.b, y, r.symm.trans (q.trans p), ?_⟩
  rw [Path.trans_range, Path.symm_range, hr, Path.trans_range, union_eq_self_of_subset_left hq', hp]

/-- An interior visit of the second path to the obstacle has a partner
on the first path. The two-visit bound determines the second time. -/
theorem Frame.inj_right (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2) :
    InjOn k (Ioo F.c F.d ∩ k ⁻¹' (k '' Icc F.a F.b ∪ F.K)) := by
  rintro t ⟨ht, h⟩ u ⟨hu, _⟩ he
  have hleft : k t ∈ k '' Icc F.a F.b :=
    h.resolve_right (disjoint_left.mp F.missB ⟨t, ht, rfl⟩)
  obtain ⟨s, hs, hst⟩ := hleft
  have hp : (s,t) ∈ pairs k T :=
    ⟨⟨F.left hs, F.right (Ioo_subset_Icc_self ht)⟩, hs.2.trans_lt (F.bc.trans ht.1), hst⟩
  have hq : (s,u) ∈ pairs k T :=
    ⟨⟨F.left hs, F.right (Ioo_subset_Icc_self hu)⟩, hs.2.trans_lt (F.bc.trans hu.1), hst.trans he⟩
  exact congrArg Prod.snd (unique_pair htwo hp hq rfl)

end Quadrisecants.Face
