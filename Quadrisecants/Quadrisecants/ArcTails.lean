import Quadrisecants.SlideRegion

/-!
# The common central gap of all outward tails

The distinguished parameter may be either endpoint. A relative neighborhood
of that parameter maps inside the open box. Every tail that starts outside
the box and proceeds away from the distinguished point misses this same
relative neighborhood.
-/

namespace Quadrisecants.Family
open Set Metric
noncomputable section

structure ParamArc {E : Type*} [NormedAddCommGroup E] (L : Set E) where
  a : ℝ
  b : ℝ
  p : ℝ
  base : p ∈ Icc a b
  k : ℝ → E
  cont : ContinuousOn k (Icc a b)
  inj : InjOn k (Icc a b)
  image : k '' Icc a b = L
  center : k p = 0

namespace ParamArc

variable {E : Type*} [NormedAddCommGroup E] {L B : Set E} (A : ParamArc L)

def exterior (B : Set E) : Set ℝ := Icc A.a A.b \ A.k ⁻¹' B

def interval (q : ℝ) : Set ℝ :=
  if A.p < q then Icc q A.b else Icc A.a q

def tail (q : ℝ) : Set E := A.k '' A.interval q

include A in
theorem closed : IsClosed L := by
  rw [← A.image]
  exact (isCompact_Icc.image_of_continuousOn A.cont).isClosed

theorem interval_sub {q : ℝ} (hq : q ∈ Icc A.a A.b) : A.interval q ⊆ Icc A.a A.b := by
  unfold interval
  split
  · exact Icc_subset_Icc_left hq.1
  · exact Icc_subset_Icc_right hq.2

theorem tail_closed {q : ℝ} (hq : q ∈ Icc A.a A.b) : IsClosed (A.tail q) := by
  have hc : IsCompact (A.interval q) := by
    unfold interval
    split <;> exact isCompact_Icc
  exact (hc.image_of_continuousOn (A.cont.mono (A.interval_sub hq))).isClosed

theorem tail_sub {q : ℝ} (hq : q ∈ Icc A.a A.b) : A.tail q ⊆ L :=
  (image_mono (f := A.k) (A.interval_sub hq)).trans A.image.subset

theorem missing (hb : (0 : E) ∈ B) : A.p ∉ A.exterior B :=
  fun h => h.2 (show A.k A.p ∈ B by rwa [A.center])

theorem outward {q t : ℝ} (ht : t ∈ A.interval q) : dist q A.p ≤ dist t A.p := by
  rw [Real.dist_eq, Real.dist_eq]
  unfold interval at ht
  split at ht
  · rename_i h
    rw [abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr (h.trans_le ht.1))]
    linarith [ht.1]
  · rename_i h
    have hq := le_of_not_gt h
    rw [abs_of_nonpos (sub_nonpos.mpr hq), abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hq))]
    linarith [ht.2]

/-- The same closed remainder of the arc contains every outward tail,
even when there are infinitely many boundary contacts. -/
theorem gap (op : IsOpen B) (hb : (0 : E) ∈ B) :
    ∃ C : Set E, IsClosed (L \ C) ∧ (0 : E) ∈ L ∩ C ∧
      ∀ q : A.exterior B, A.tail q ⊆ L \ C := by
  have hm := (A.cont A.p A.base).preimage_mem_nhdsWithin
    (op.mem_nhds (show A.k A.p ∈ B by rwa [A.center]))
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhdsWithin_iff.mp hm
  let S := Icc A.a A.b \ ball A.p δ
  have hc : IsCompact S := isCompact_Icc.inter_right isOpen_ball.isClosed_compl
  have sub : S ⊆ Icc A.a A.b := fun _ h => h.1
  have hk := (hc.image_of_continuousOn (A.cont.mono sub)).isClosed
  refine ⟨(A.k '' S)ᶜ, A.closed.sdiff hk.isOpen_compl, ⟨?_, ?_⟩, ?_⟩
  · exact A.image.subset ⟨A.p, A.base, A.center⟩
  · rintro ⟨t, ht, he⟩
    have et := A.inj ht.1 A.base (he.trans A.center.symm)
    exact ht.2 (et.symm ▸ mem_ball_self hd)
  · intro q y hy
    refine ⟨A.tail_sub q.property.1 hy, ?_⟩
    obtain ⟨t, ht, rfl⟩ := hy
    apply not_not.mpr
    refine ⟨t, ⟨A.interval_sub q.property.1 ht, ?_⟩, rfl⟩
    intro hin
    exact q.property.2 (hs ⟨mem_ball.mpr ((A.outward ht).trans_lt (mem_ball.mp hin)), q.property.1⟩)

end ParamArc
end
end Quadrisecants.Family
