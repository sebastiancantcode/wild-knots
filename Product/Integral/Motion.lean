module

public import Product.Integral.Track
public import Product.Integral.Transfer

@[expose] public section

/-!
# Integral homology of a track relative to its initial collar

The closed track can be moved out of the interval, carrying all its points
forward in time. The motion extends to the ambient space by a bounded
displacement. Applying transfer therefore kills every relative class.
-/

namespace WildKnot.Integral
open Set Topology unitInterval
open WildKnot.Track (clip advance advance_collar escape)
open Slide (motion backward bound)
noncomputable section

variable {N Z : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Integral singular homology of the open track complement relative to
its initial collar vanishes in every nonnegative degree. -/
theorem track_relative (f : C(I,C(N,Z))) (h : ∀ t, IsEmbedding (f t))
    (n : ℕ) {x : Chain (ℝ × Z) (n+1)} (hx : x ∈ onSet (n+1) (track f))
    (hd : boundary n x ∈ onSet n (collar f)) :
    BoundsRel (track f) (collar f) x := by
  let g (p : (I × I) × N) := f p.1.2 p.2 - f p.1.1 p.2
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  let r := max 1 b
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs (t u : I) (z : N) : dist (f u z) (f t z) ≤ r := by
    rw [dist_eq_norm]
    exact (hb ((t,u),z) (mem_univ _)).trans (le_max_right _ _)
  obtain ⟨D,hD,h0,hr'⟩ := ProductTrack.displacement f h isOpen_univ
    (fun _ _ => mem_univ _) hr hs
  have hR : 0 < max 5 (r+1) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (le_max_left _ _)
  refine relative_of_motion (track_open f) (collar_open f) inter_subset_left
    (Subset.refl _) (Subset.refl _) hR (motion D) ?_ ?_ ?_ ?_ ?_ n hx hd
  · intro p
    have hz : advance false 0 p.1 = p.1 := by simp [Track.advance]
    change (advance false 0 p.1,D ((clip p.1,clip (advance false 0 p.1)),p.2) + p.2) = p
    rw [hz,h0 _ _ _ (Or.inl rfl),zero_add]
  · exact fun _ ht _ hy hp => hy (backward hD ht hp)
  · intro t ht p hy hp
    exact hy ⟨backward hD ht hp.1,advance_collar false ht hp.2⟩
  · intro p hy hp
    exact hy ⟨backward hD (right_mem_Icc.mpr zero_le_one) hp,escape false hp.1⟩
  · exact fun _ ht p _ _ => bound hr' ht p

end
end WildKnot.Integral
