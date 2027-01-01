import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Separating two closed sets with prescribed signs on an edge

First extend the edge values, then use two continuous corrections
vanishing on the edge. On each compact block a single mesh bound
keeps every cell with both signs away from the two closed sets.
-/

namespace Quadrisecants.StripSigns

open Set Metric

variable {S : Type*} [MetricSpace S] {A B E K : Set S} {t f : S → ℝ} {d : ℝ}

/-- Preserve the signed edge coordinate while separating the two
closed sets strictly. No bound on the range of the coordinate is needed. -/
theorem extend (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (he : IsCompact E) (ht : ContinuousOn t E)
    (hl : ∀ x ∈ A ∩ E, t x < d) (hr : ∀ x ∈ B ∩ E, d < t x) :
    ∃ f : S → ℝ, Continuous f ∧ (∀ x ∈ A, f x < 0) ∧ (∀ x ∈ B, 0 < f x) ∧
      ∀ x ∈ E, f x = t x - d := by
  let edge : C(E, ℝ) := ⟨E.domRestrict (fun x => t x - d),
    (ht.sub continuousOn_const).domRestrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq he.isClosed edge
  have ge (x : S) (hx : x ∈ E) : g x = t x - d :=
    DFunLike.congr_fun hg (⟨x,hx⟩ : E)
  -- The bad parts of A and B are closed and do not meet the edge.
  have da : Disjoint (B ∪ E) (A ∩ {x | 0 ≤ g x}) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) ⟨hxa, h⟩
    · exact Set.disjoint_left.mp hd hxa hx
    exact (not_lt_of_ge h) ((ge x hx).trans_lt (sub_neg.mpr (hl x ⟨hxa,hx⟩)))
  have db : Disjoint (A ∪ E) (B ∩ {x | g x ≤ 0}) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) ⟨hxb, h⟩
    · exact Set.disjoint_left.mp hd hx hxb
    exact (not_lt_of_ge h) ((sub_pos.mpr (hr x ⟨hxb,hx⟩)).trans_eq (ge x hx).symm)
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed
    (hb.union he.isClosed) (ha.inter (isClosed_le continuous_const g.continuous)) da
  obtain ⟨v, hv₀, hv₁, hv⟩ := exists_continuous_zero_one_of_isClosed
    (ha.union he.isClosed) (hb.inter (isClosed_le g.continuous continuous_const)) db
  refine ⟨fun x => g x + v x * (1 + |g x|) - u x * (1 + |g x|), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro x hx
    dsimp only
    rw [show v x = 0 from hv₀ (.inl hx), zero_mul, add_zero]
    rcases lt_or_ge (g x) 0 with h | h
    · exact sub_neg.mpr (h.trans_le (mul_nonneg (hu x).1 (add_nonneg zero_le_one (abs_nonneg _))))
    rw [show u x = 1 from hu₁ ⟨hx,h⟩, one_mul, abs_of_nonneg h]
    linarith
  · intro x hx
    dsimp only
    rw [show u x = 0 from hu₀ (.inl hx), zero_mul, sub_zero]
    rcases lt_or_ge 0 (g x) with h | h
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (hv x).1 (add_nonneg zero_le_one (abs_nonneg _)))
    rw [show v x = 1 from hv₁ ⟨hx,h⟩, one_mul, abs_of_nonpos h]
    linarith
  · intro x hx
    dsimp only
    rw [show u x = 0 from hu₀ (.inr hx), show v x = 0 from hv₀ (.inr hx),
      zero_mul, add_zero, sub_zero, ge x hx]

/-- A cell with a negative and a nonnegative sample avoids both
obstacles if its diameter is at most this block's mesh bound. -/
theorem clearance (ha : IsClosed A) (hb : IsClosed B) (hf : Continuous f)
    (hneg : ∀ x ∈ A, f x < 0) (hpos : ∀ x ∈ B, 0 < f x) (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C ⊆ K, diam C ≤ δ →
      (∃ x ∈ C, f x < 0) → (∃ y ∈ C, 0 ≤ f y) → Disjoint C A ∧ Disjoint C B := by
  obtain ⟨a, ha', h₁⟩ := (hk.inter_right ha).exists_cthickening_subset_open
    (isOpen_lt hf (continuous_const (y := (0 : ℝ)))) (fun x hx => hneg x hx.2)
  obtain ⟨b, hb', h₂⟩ := (hk.inter_right hb).exists_cthickening_subset_open
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hf) (fun x hx => hpos x hx.2)
  refine ⟨min a b, lt_min ha' hb', ?_⟩
  rintro C hc hd ⟨x,hx,hfx⟩ ⟨y,hy,hfy⟩
  have hbounded := hk.isBounded.subset hc
  constructor
  · apply Set.disjoint_left.mpr
    intro z hz hza
    have hyz := (dist_le_diam_of_mem hbounded hy hz).trans (hd.trans (min_le_left a b))
    exact (not_lt_of_ge hfy) (h₁ (mem_cthickening_of_dist_le y z a _ ⟨hc hz,hza⟩ hyz))
  · apply Set.disjoint_left.mpr
    intro z hz hzb
    have hxz := (dist_le_diam_of_mem hbounded hx hz).trans (hd.trans (min_le_right a b))
    exact (not_lt_of_ge hfx.le) (h₂ (mem_cthickening_of_dist_le x z b _ ⟨hc hz,hzb⟩ hxz))

end Quadrisecants.StripSigns
