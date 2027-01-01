import Quadrisecants.WildBox

/-!
# The two radial orders in a realized angular rectangle

Both classes are recorded in the original parameter plane. Swapping
coordinates on the near-first class gives the far-first convention
used by the secant construction.
-/

namespace Quadrisecants

open Set Metric

namespace Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {γ : ℝ → E} {p : E} {I J : Set ℝ} {z : ℝ × ℝ}

theorem mem_swap_orderedZeros :
    z ∈ Prod.swap '' orderedZeros γ p J I ↔
      z ∈ zeros γ p I J ∧ ‖γ z.1 - p‖ < ‖γ z.2 - p‖ := by
  constructor
  · rintro ⟨w, ⟨⟨⟨hj, hi⟩, he⟩, hr⟩, rfl⟩
    exact ⟨⟨⟨hi, hj⟩, he.symm⟩, hr⟩
  · rintro ⟨⟨⟨hi, hj⟩, he⟩, hr⟩
    exact ⟨z.swap, ⟨⟨⟨hj, hi⟩, he.symm⟩, hr⟩, Prod.swap_swap z⟩

end Angular

namespace Face

open Angular Families EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The planar difference, the lifted directions and the actual arc all
give the same compact set. The no-four condition is needed only for
injectivity of its two time projections. -/
structure OrientedZero (γ : ℝ → E) (k : ℝ → sphere (0 : E) 1)
    (σ : sphere (0 : E) 1 → ℂ) (B a b u v : ℝ) : Prop where
  sphere_eq : {z ∈ Icc a b ×ˢ Icc u v | k z.1 = k z.2} =
    zeros γ (γ 0) (Icc a b) (Icc u v)
  chart_eq : {z ∈ Icc a b ×ˢ Icc u v | σ (k z.2) - σ (k z.1) = 0} =
    zeros γ (γ 0) (Icc a b) (Icc u v)
  nonempty : (zeros γ (γ 0) (Icc a b) (Icc u v)).Nonempty
  inside : zeros γ (γ 0) (Icc a b) (Icc u v) ⊆ Ioo a b ×ˢ Ioo u v
  compact : IsCompact (zeros γ (γ 0) (Icc a b) (Icc u v))
  far_compact : IsCompact (orderedZeros γ (γ 0) (Icc a b) (Icc u v))
  near_compact : IsCompact (Prod.swap '' orderedZeros γ (γ 0) (Icc u v) (Icc a b))
  partition : zeros γ (γ 0) (Icc a b) (Icc u v) =
    orderedZeros γ (γ 0) (Icc a b) (Icc u v) ∪
    Prod.swap '' orderedZeros γ (γ 0) (Icc u v) (Icc a b)
  disjoint : Disjoint (orderedZeros γ (γ 0) (Icc a b) (Icc u v))
    (Prod.swap '' orderedZeros γ (γ 0) (Icc u v) (Icc a b))
  projections : Local.marked (γ '' Icc (-B) B) = ∅ →
    InjOn Prod.fst (zeros γ (γ 0) (Icc a b) (Icc u v)) ∧
    InjOn Prod.snd (zeros γ (γ 0) (Icc a b) (Icc u v))

/-- Apply to the intervals, pole, edge exclusions and hit supplied by
`BadBox.realized`, with the sphere lift from `rectangle` or `wild_rectangle`. -/
theorem BadBox.oriented_zeros {γ : ℝ → E} {B a b u v : ℝ}
    {k : ℝ → sphere (0 : E) 1} {o : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → ℂ}
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hk : ∀ t ∈ domain B, (k t : E) = look γ t)
    (hp : Plane o σ) (hbu : b < u)
    (ha : Icc a b ⊆ domain B) (hu : Icc u v ⊆ domain B)
    (ho : o ∉ k '' Icc a b ∪ k '' Icc u v)
    (hs : ∀ s ∈ Icc a b, k s ≠ k u ∧ k s ≠ k v)
    (ht : ∀ t ∈ Icc u v, k a ≠ k t ∧ k b ≠ k t)
    (hit : ∃ x ∈ Ioo a b, ∃ t ∈ Ioo u v, k x = k t) :
    OrientedZero γ k σ B a b u v := by
  have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le, hB.le⟩
  have hI := ha.trans dom_subset
  have hJ := hu.trans dom_subset
  have hd : Disjoint (Icc a b) (Icc u v) :=
    disjoint_left.mpr fun _ hx hy => hbu.not_ge (hy.1.trans hx.2)
  have eq : {z ∈ Icc a b ×ˢ Icc u v | k z.1 = k z.2} =
      zeros γ (γ 0) (Icc a b) (Icc u v) := by
    ext z
    apply and_congr_right
    intro hz
    rw [← Subtype.val_inj, hk _ (ha hz.1), hk _ (hu hz.2)]
  refine ⟨eq, ?_, ?_, ?_, compact_zeros hc hi h0 hI hJ isCompact_Icc isCompact_Icc,
    compact_orderedZeros hc hi h0 hI hJ hd isCompact_Icc isCompact_Icc,
    (compact_orderedZeros hc hi h0 hJ hI hd.symm isCompact_Icc isCompact_Icc).image
      continuous_swap, ?_, ?_, fun hm => injective_projections hi h0 hm hI hJ hd⟩
  · rw [← eq]
    ext z
    apply and_congr_right
    intro hz
    rw [sub_eq_zero, (hp.inj ho).eq_iff (.inr ⟨_, hz.2, rfl⟩) (.inl ⟨_, hz.1, rfl⟩),
      eq_comm]
  · rw [← eq]
    obtain ⟨x, hx, t, ht', e⟩ := hit
    exact ⟨(x, t), ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self ht'⟩, e⟩
  · rw [← eq]
    rintro ⟨x, t⟩ ⟨⟨hx, hy⟩, e⟩
    exact ⟨⟨hx.1.lt_of_ne fun h => (ht t hy).1 ((congrArg k h).trans e),
      hx.2.lt_of_ne fun h => (ht t hy).2 ((congrArg k h.symm).trans e)⟩,
      ⟨hy.1.lt_of_ne fun h => (hs x hx).1 (e.trans (congrArg k h.symm)),
      hy.2.lt_of_ne fun h => (hs x hx).2 (e.trans (congrArg k h))⟩⟩
  · ext z
    rw [mem_union, mem_swap_orderedZeros]
    refine ⟨fun hz => ?_, fun h => h.elim And.left And.left⟩
    have hlt : z.1 < z.2 := (hz.1.1.2.trans_lt hbu).trans_le hz.1.2.1
    rcases (radii_ne hi h0 (hI hz.1.1) (hJ hz.1.2) hlt.ne hz.2).lt_or_gt with h | h
    · exact .inr ⟨hz, h⟩
    · exact .inl ⟨hz, h⟩
  · exact disjoint_left.mpr fun _ hf hn =>
      lt_asymm hf.2 (mem_swap_orderedZeros.mp hn).2

end Face
end Quadrisecants
