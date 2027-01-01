import Quadrisecants.CutHeightBase

/-! Orienting the straight diameter by the order on the original arc. -/

namespace Quadrisecants.EndCollar.CutBall
open Set
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p q : ℝ}
    (B : CutBall (f '' Icc a b))

private theorem orient (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {l r : ℝ} (lr : l ≤ r) (sub : Icc l r ⊆ Icc a b)
    (hs : MapsTo f (Icc l r) B.solid) (rise : Prop) :
    ∃ D : CutBall (f '' Icc a b), D.center = B.center ∧ D.solid = B.solid ∧
      (rise → StrictMonoOn (D.height ∘ f) (Icc l r)) ∧
      (¬rise → StrictAntiOn (D.height ∘ f) (Icc l r)) := by
  have cont := B.height_cont.comp (hf.mono sub) hs
  have inj : InjOn (B.height ∘ f) (Icc l r) := by
    intro u hu v hv e
    apply hi (sub hu) (sub hv)
    change B.height (f u) = B.height (f v) at e
    exact (B.from_axis (hs hu) (mem_image_of_mem _ (sub hu))).symm.trans
      ((congrArg (fun t => B.e (0,t)) e).trans (B.from_axis (hs hv)
        (mem_image_of_mem _ (sub hv))))
  rcases cont.strictMonoOn_of_injOn_Icc' lr inj with h | h
  · by_cases g : rise
    · exact ⟨B,rfl,rfl,fun _ => h,fun ng => (ng g).elim⟩
    exact ⟨B.flip,B.flip_center,B.flip_solid,fun u => (g u).elim,
      fun _ _ hu _ hv lt => neg_lt_neg (h hu hv lt)⟩
  by_cases g : rise
  · exact ⟨B.flip,B.flip_center,B.flip_solid,fun _ _ hu _ hv lt => neg_lt_neg (h hu hv lt),
      fun ng => (ng g).elim⟩
  exact ⟨B,rfl,rfl,fun u => (g u).elim,fun _ => h⟩

theorem directed (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hq : q ∈ Ioo a b) (he : B.center = f q)
    (ha : f a ∉ B.solid) (hb : f b ∉ B.solid) (miss : f p ∉ B.solid) :
    ∃ D : CutBall (f '' Icc a b), D.center = f q ∧ D.solid = B.solid ∧
      ∀ t ∈ Icc a b, f t ∈ D.solid →
        (q < p → t < p ∧ (0 < D.height (f t) ↔ q < t)) ∧
        (p < q → p < t ∧ (0 < D.height (f t) ↔ t < q)) := by
  obtain ⟨l,r,al,lq,qr,rb,closed,_⟩ := B.diameter hf hi hq he ha hb
  have sub := Icc_subset_Icc al.le rb.le
  have full : MapsTo f (Icc l r) B.solid :=
    fun _ ht => (closed.symm.subset (mem_image_of_mem _ ht)).1
  obtain ⟨D,dc,ds,up,dn⟩ := B.orient hf hi (lq.trans qr).le sub full (q < p)
  refine ⟨D,dc.trans he,ds,fun t ht hit => ?_⟩
  obtain ⟨v,hv,ve⟩ := closed.subset ⟨ds.subset hit,mem_image_of_mem _ ht⟩
  obtain rfl := hi (sub hv) ht ve
  have hq' : q ∈ Icc l r := ⟨lq.le,qr.le⟩
  have z : (D.height ∘ f) q = 0 := by rw [Function.comp_apply,← he,← dc,D.height_center]
  constructor
  · intro qp
    have rp : r < p := lt_of_not_ge (fun pr => miss (full ⟨(lq.trans qp).le,pr⟩))
    refine ⟨hv.2.trans_lt rp,?_⟩
    exact (z ▸ ((up qp).lt_iff_lt hq' hv) :
      0 < (D.height ∘ f) v ↔ q < v)
  · intro pq
    have pl : p < l := lt_of_not_ge (fun lp => miss (full ⟨lp,(pq.trans qr).le⟩))
    refine ⟨pl.trans_le hv.1,?_⟩
    exact (z ▸ ((dn pq.not_gt).lt_iff_gt hq' hv) :
      0 < (D.height ∘ f) v ↔ v < q)

end
end Quadrisecants.EndCollar.CutBall
