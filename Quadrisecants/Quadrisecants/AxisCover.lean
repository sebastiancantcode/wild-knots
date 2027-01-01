import Quadrisecants.Rectangles

/-! Finite covers of a compact real set and its copy on the horizontal axis. -/

namespace Quadrisecants.AxisCover

open Set

variable {K U : Set ℝ} {V : Set (ℝ × ℝ)} {ε : ℝ}

/-- Choose the horizontal intervals and a common positive half-height at once.
The same family works for both prescribed neighborhoods. -/
theorem exists_intervals_and_rectangles (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hV : IsOpen V)
    (hKV : ∀ x ∈ K, (x, (0 : ℝ)) ∈ V) (hε : 0 < ε) :
    ∃ (F : Set (ℝ × ℝ)) (t : ℝ), t < ε ∧ Rectangles.RectCover K t F ∧
      F.PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      (∀ p ∈ F, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U ∧ Rectangles.rect t p ⊆ V) ∧
      ∀ x ∈ K, ∃ p ∈ F, x ∈ Ioo p.1 p.2 := by
  obtain ⟨t, F, ht, hc, hs⟩ := Rectangles.exists_thin_rectangles hK
    ((hU.preimage continuous_fst).inter hV) (fun x hx ↦ ⟨hKU hx, hKV x hx⟩) hε
  have h0 : (0 : ℝ) ∈ Icc (-t) t := ⟨neg_nonpos.mpr hc.pos.le, hc.pos.le⟩
  refine ⟨F, t, ht, hc, ?_, ?_, ?_⟩
  · intro p hp q hq hne
    exact disjoint_left.mpr fun x hx hy ↦
      disjoint_left.mp (hc.disjoint hp hq hne)
        (show (x, 0) ∈ Rectangles.rect t p from ⟨hx, h0⟩) ⟨hy, h0⟩
  · intro p hp
    refine ⟨hc.ordered hp, ?_, (hs p hp).trans inter_subset_right⟩
    exact fun x hx ↦ (hs p hp (a := (x, 0)) ⟨hx, h0⟩).1
  · intro x hx
    obtain ⟨p, hp, hi⟩ := hc.covers x hx
    rw [Rectangles.interior_rect] at hi
    exact ⟨p, hp, hi.1⟩

/-- Pairwise disjoint nondegenerate closed intervals inside an open neighborhood,
covering the compact set by their interiors. -/
theorem exists_intervals (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ F.PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      (∀ p ∈ F, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U) ∧
      ∀ x ∈ K, ∃ p ∈ F, x ∈ Ioo p.1 p.2 := by
  obtain ⟨F, _, _, hc, hd, hs, hx⟩ := exists_intervals_and_rectangles hK hU hKU
    isOpen_univ (fun _ _ ↦ mem_univ _) zero_lt_one
  exact ⟨F, hc.finite, hd, fun p hp ↦ ⟨(hs p hp).1, (hs p hp).2.1⟩, hx⟩

/-- A common positive half-height suffices for a disjoint cover in the plane. -/
theorem exists_rectangles (hK : IsCompact K) (hV : IsOpen V)
    (hKV : ∀ x ∈ K, (x, (0 : ℝ)) ∈ V) :
    ∃ t > (0 : ℝ), ∃ F : Set (ℝ × ℝ), F.Finite ∧
      F.PairwiseDisjoint (fun p ↦ Icc p.1 p.2 ×ˢ Icc (-t) t) ∧
      (∀ p ∈ F, p.1 < p.2 ∧ Icc p.1 p.2 ×ˢ Icc (-t) t ⊆ V) ∧
      ∀ x ∈ K, ∃ p ∈ F, (x, (0 : ℝ)) ∈ interior (Icc p.1 p.2 ×ˢ Icc (-t) t) := by
  obtain ⟨t, F, _, hc, hs⟩ := Rectangles.exists_thin_rectangles hK hV hKV zero_lt_one
  exact ⟨t, hc.pos, F, hc.finite, hc.disjoint, fun p hp ↦ ⟨hc.ordered hp, hs p hp⟩, hc.covers⟩

end Quadrisecants.AxisCover
