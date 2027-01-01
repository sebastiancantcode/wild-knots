import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Normalize

namespace Quadrisecants.Jordan

open Set Metric

/-- A point of the open disk off a chord lies in a convex cap disjoint
from the chord. The closure of that cap reaches a nonempty relatively
open part of the circle. -/
theorem chord_half {x y t : ℂ} (hx : x ∈ sphere (0 : ℂ) 1)
    (_hy : y ∈ sphere (0 : ℂ) 1) (_hxy : x ≠ y)
    (ht : t ∈ ball (0 : ℂ) 1 \ segment ℝ x y) :
    ∃ C : Set ℂ, t ∈ C ∧ IsPreconnected C ∧ C ⊆ (ball 0 1 \ segment ℝ x y) ∧
      ∃ W : Set ℂ, IsOpen W ∧ (W ∩ sphere 0 1).Nonempty ∧
        W ∩ sphere 0 1 ⊆ closure C := by
  have hc : IsClosed (segment ℝ x y) := by
    rw [← Path.range_segment]
    exact (isCompact_range (Path.segment x y).continuous).isClosed
  obtain ⟨f, a, hta, hsep⟩ :=
    geometric_hahn_banach_point_closed (convex_segment x y) hc ht.2
  let W := {z : ℂ | f z < a}
  have ho : IsOpen W := isOpen_lt f.continuous continuous_const
  have hv : Convex ℝ W := convex_halfSpace_lt f.toLinearMap.isLinear a
  have hne : (W ∩ sphere (0 : ℂ) 1).Nonempty := by
    rcases lt_or_ge (f t) 0 with hn | hn
    · have ht₀ : t ≠ 0 := fun e => hn.ne (e ▸ map_zero f)
      refine ⟨NormedSpace.normalize t, ?_,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize ht₀)⟩
      change f (‖t‖⁻¹ • t) < a
      rw [map_smul, smul_eq_mul]
      apply lt_of_le_of_lt _ hta
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ht₀)]
      simpa only [one_mul] using
        mul_le_mul_of_nonpos_right (mem_ball_zero_iff.mp ht.1).le hn.le
    · have ha := hn.trans_lt hta
      have hfx := ha.trans (hsep x (left_mem_segment ℝ x y))
      refine ⟨-x, ?_, mem_sphere_zero_iff_norm.mpr
        ((norm_neg x).trans (mem_sphere_zero_iff_norm.mp hx))⟩
      change f (-x) < a
      rw [map_neg]
      exact (neg_lt_zero.mpr hfx).trans ha
  refine ⟨W ∩ ball 0 1, ⟨hta, ht.1⟩, (hv.inter (convex_ball _ _)).isPreconnected,
    ?_, W, ho, hne, ?_⟩
  · exact fun z hz => ⟨hz.2, fun h => (hsep z h).not_ge (le_of_lt hz.1)⟩
  · apply Subset.trans _ ho.inter_closure
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun _ h => ⟨h.1, sphere_subset_closedBall h.2⟩

end Quadrisecants.Jordan
