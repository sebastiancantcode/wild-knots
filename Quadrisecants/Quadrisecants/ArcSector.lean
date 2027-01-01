import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.PathConnected

namespace Quadrisecants.Double

open Set Metric

/-- A compact connected portion of the circle avoiding both ends of a
chord has a connected inward collar disjoint from the chord. -/
theorem arc_sector {x y : ℂ} {A : Set ℂ} (hx : x ∈ sphere (0 : ℂ) 1)
    (hy : y ∈ sphere (0 : ℂ) 1) (hxy : x ≠ y) (hc : IsCompact A)
    (hp : IsPreconnected A) (ha : A ⊆ sphere 0 1) (hx' : x ∉ A) (hy' : y ∉ A) :
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ ball 0 1 \ segment ℝ x y ∧ A ⊆ closure C := by
  have miss : A ⊆ (segment ℝ x y)ᶜ := by
    intro z hz he
    have hseg : z ∈ openSegment ℝ x y := mem_openSegment_of_ne_left_right
      (fun h : x = z => hx' (h.symm ▸ hz)) (fun h : y = z => hy' (h.symm ▸ hz)) he
    exact disjoint_left.mp sphere_disjoint_ball (ha hz)
      (openSegment_subset_ball_of_ne (sphere_subset_closedBall hx)
        (sphere_subset_closedBall hy) hxy hseg)
  have hclosed : IsClosed (segment ℝ x y) := by
    rw [← Path.range_segment]
    exact (isCompact_range (Path.segment x y).continuous).isClosed
  let f := fun p : ℝ × ℂ => p.1 • p.2
  have cf : Continuous f := continuous_fst.smul continuous_snd
  have hsub : ({1} : Set ℝ) ×ˢ A ⊆ f ⁻¹' (segment ℝ x y)ᶜ := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    change r = 1 at hr
    change r • z ∈ (segment ℝ x y)ᶜ
    rw [hr, one_smul]
    exact miss hz
  obtain ⟨U, V, ho, _, hu, hv, huv⟩ := generalized_tube_lemma
    isCompact_singleton hc (hclosed.isOpen_compl.preimage cf) hsub
  obtain ⟨l, hl, hs⟩ := exists_Ioc_subset_of_mem_nhds'
    (ho.mem_nhds (hu (mem_singleton 1))) zero_lt_one
  refine ⟨f '' (Ioo l 1 ×ˢ A), (isPreconnected_Ioo.prod hp).image f cf.continuousOn, ?_, ?_⟩
  · rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    refine ⟨?_, huv (a := (r, z)) ⟨hs (Ioo_subset_Ioc_self hr), hv hz⟩⟩
    rw [mem_ball_zero_iff]
    change ‖r • z‖ < 1
    rw [norm_smul_of_nonneg (hl.1.trans hr.1.le), mem_sphere_zero_iff_norm.mp (ha hz),
      mul_one]
    exact hr.2
  · intro z hz
    refine image_closure_subset_closure_image cf ⟨(1, z), ?_, one_smul ℝ z⟩
    rw [closure_prod_eq, closure_Ioo hl.2.ne]
    exact ⟨right_mem_Icc.mpr hl.2.le, subset_closure hz⟩

end Quadrisecants.Double
