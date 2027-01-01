import Quadrisecants.DiskChord

/-! Split a chord whose endpoint images coincide into two simple arcs
running from the common image to the image of the midpoint. -/

namespace Quadrisecants.Jordan

open Set Metric

variable {S : Type*} [TopologicalSpace S]

private theorem split_at {f : ℝ → S} (hc : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Ioo 0 1)) (he : f 0 = f 1) (h0 : f 0 ∉ f '' Ioo 0 1)
    {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    ∃ p q : Path (f 0) (f m), Function.Injective p ∧ Function.Injective q ∧
      range p ∩ range q = {f 0,f m} ∧ range p ∪ range q = f '' Icc 0 1 := by
  have il : InjOn f (Ico 0 1) := by
    have h : InjOn f (insert 0 (Ioo 0 1)) := (injOn_insert (by simp)).mpr ⟨hi,h0⟩
    exact h.mono fun _ ht => ht.1.eq_or_lt.imp Eq.symm (fun hl => ⟨hl,ht.2⟩)
  have ir : InjOn f (Ioc 0 1) := by
    have h : InjOn f (insert 1 (Ioo 0 1)) := (injOn_insert (by simp)).mpr ⟨hi,he ▸ h0⟩
    exact h.mono fun _ ht => ht.2.eq_or_lt.imp_right (fun hr => ⟨ht.1,hr⟩)
  have hl : range (Path.segment 0 m) = Icc 0 m := by
    rw [Path.range_segment,segment_eq_Icc hm.1.le]
  have hr : range (Path.segment 1 m) = Icc m 1 := by
    rw [Path.range_segment,segment_symm,segment_eq_Icc hm.2.le]
  have sl : range (Path.segment 0 m) ⊆ Ico 0 1 :=
    fun _ ht => ⟨(hl.subset ht).1,(hl.subset ht).2.trans_lt hm.2⟩
  have sr : range (Path.segment 1 m) ⊆ Ioc 0 1 :=
    fun _ ht => ⟨hm.1.trans_le (hr.subset ht).1,(hr.subset ht).2⟩
  let p := (Path.segment 0 m).map' (hc.mono (sl.trans Ico_subset_Icc_self))
  let q : Path (f 0) (f m) :=
    ((Path.segment 1 m).map' (hc.mono (sr.trans Ioc_subset_Icc_self))).cast he rfl
  have rp : range p = f '' Icc 0 m := by
    change range (f ∘ Path.segment 0 m) = _
    rw [range_comp,hl]
  have rq : range q = f '' Icc m 1 := by
    change range (f ∘ Path.segment 1 m) = _
    rw [range_comp,hr]
  refine ⟨p,q,?_,?_,?_,?_⟩
  · exact fun s t e => Path.segment_injective_of_ne hm.1.ne
      (il (sl (mem_range_self s)) (sl (mem_range_self t)) e)
  · exact fun s t e => Path.segment_injective_of_ne hm.2.ne'
      (ir (sr (mem_range_self s)) (sr (mem_range_self t)) e)
  · refine Subset.antisymm ?_ (pair_subset ⟨p.source_mem_range,q.source_mem_range⟩
      ⟨p.target_mem_range,q.target_mem_range⟩)
    rw [rp,rq]
    rintro _ ⟨⟨s,hs,rfl⟩,⟨t,ht,et⟩⟩
    rcases hs.1.eq_or_lt with rfl | hpos
    · exact mem_insert _ _
    have eq := ir ⟨hm.1.trans_le ht.1,ht.2⟩ ⟨hpos,hs.2.trans hm.2.le⟩ et
    have em := hs.2.antisymm (ht.1.trans eq.le)
    exact Or.inr (congrArg f em)
  · rw [rp,rq,← image_union,Icc_union_Icc_eq_Icc hm.1.le hm.2.le]

theorem loop_split {φ : ℂ → S} (hc : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (ball 0 1)) {x y : ℂ}
    (hx : x ∈ sphere 0 1) (hy : y ∈ sphere 0 1) (hne : x ≠ y)
    (he : φ x = φ y) (hoff : φ x ∉ φ '' ball 0 1) :
    ∃ z : S, ∃ p q : Path (φ x) z, Function.Injective p ∧ Function.Injective q ∧
      range p ∩ range q = {φ x,z} ∧ range p ∪ range q = φ '' segment ℝ x y ∧
      z ∈ φ '' ball 0 1 := by
  let g := (AffineMap.lineMap x y : ℝ → ℂ)
  have cx := sphere_subset_closedBall hx
  have cy := sphere_subset_closedBall hy
  have mo : MapsTo g (Ioo 0 1) (ball 0 1) := fun _ ht =>
    openSegment_subset_ball_of_ne cx cy hne (lineMap_mem_openSegment ℝ x y ht)
  have mc : MapsTo g (Icc 0 1) (closedBall 0 1) := fun _ ht =>
    (convex_closedBall _ _).segment_subset cx cy (lineMap_mem_segment ℝ x y ht)
  have eg : (φ ∘ g) 0 = φ x := by simp [g]
  have eq : (φ ∘ g) 0 = (φ ∘ g) 1 := by simp [g,he]
  have off : (φ ∘ g) 0 ∉ (φ ∘ g) '' Ioo 0 1 := by
    rw [eg,image_comp]
    exact fun h => hoff (image_mono (mapsTo_iff_image_subset.mp mo) h)
  have hm : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨half_pos zero_lt_one,half_lt_self zero_lt_one⟩
  obtain ⟨p,q,ip,iq,meet,cov⟩ := split_at
    (hc.comp AffineMap.lineMap_continuous.continuousOn mc)
    (hi.comp (AffineMap.lineMap_injective ℝ hne).injOn mo) eq off hm
  rw [← eg,segment_eq_image_lineMap,← image_comp]
  exact ⟨_,p,q,ip,iq,meet,cov,⟨_,mo hm,rfl⟩⟩

end Quadrisecants.Jordan
