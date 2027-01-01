import Quadrisecants.Region

/-! Convert a separating disk in the unit sphere into a contact chart
for a vector-valued map on the original time set. -/

namespace Quadrisecants.Separator

open Set Metric Matching Realize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : Set ℝ} {C : Set (ℝ × ℝ)} {h : ℝ → E}
  {k : ℝ → sphere (0:E) 1}

/-- All pairs of the specified component run between these two time sets.
All shared directions arise from the interiors of both time sets. -/
structure Visits (k : ℝ → sphere (0:E) 1) (T : Set ℝ) (C : Set (ℝ × ℝ)) where
  A : Set ℝ
  B : Set ℝ
  ca : IsCompact A
  cb : IsCompact B
  path : IsPreconnected A
  sa : A ⊆ T
  sb : B ⊆ T
  order : ∀ s ∈ A, ∀ t ∈ B, s < t
  cover : ∀ q ∈ C, q.1 ∈ A ∧ q.2 ∈ B
  inner : k '' A ∩ k '' B ⊆ k '' interior A ∩ k '' interior B

theorem Visits.chart (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hk : ∀ t ∈ T, (k t : E) = h t) (hc : ContinuousOn k T)
    (htwo : ∀ w, {t ∈ T | h t = w}.encard ≤ 2)
    (hne : C.Nonempty) (hC : C ⊆ pairs h T)
    (v : Visits k T C) (d : Region (k '' v.A) (k '' v.B)) :
    Nonempty (ContactChart.Chart h T C) := by
  have heq : ∀ u ∈ T, ∀ w ∈ T, h u = h w ↔ k u = k w := by
    intro u hu w hw
    rw [← hk u hu,← hk w hw,Subtype.coe_inj]
  have hi := contact_injective heq htwo v.sa v.sb v.order
  have cross (q) (hq : q ∈ C) : k q.1 ∈ k '' v.A ∩ k '' v.B := by
    obtain ⟨a,b⟩ := v.cover q hq
    have e := (heq _ (v.sa a) _ (v.sb b)).mp (hC hq).2.2
    exact ⟨⟨_,a,rfl⟩,_,b,e.symm⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨φ,chart,along,axis,side⟩ := region_chart hd hs (hc.mono v.sa) (hc.mono v.sb)
    v.ca v.cb v.path ⟨_,cross p hp⟩ v.inner hi d
  have hb := (disk_facts d.cont d.inj d.opened).2.2.2.2
  have lift (t) (ht : t ∈ T) (x y) (eq : h t = (φ x y : E)) :
      k t = φ x y := Subtype.ext ((hk t ht).trans eq)
  refine ⟨⟨fun x y => (φ x y : E),chart,v.A,v.B,v.ca,v.cb,v.sa,v.sb,v.order,?_,?_,?_,?_⟩⟩
  · intro s ha x y eq
    have he := lift s (v.sa ha) x y eq
    by_contra! hy
    have hm := (side x y).mpr hy.le
    have hn : φ x y ∉ d.g '' sphere 0 1 := fun h => hy.ne (congrArg Subtype.val ((axis x y).mp h))
    exact disjoint_left.mp d.outside (hb.subset ⟨hm,hn⟩) ⟨s,ha,he⟩
  · intro t ht x y eq
    exact (side x y).mp (d.sub ⟨t,ht,lift t (v.sb ht) x y eq⟩)
  · intro s hs' x eq
    have ht := union_subset v.sa v.sb hs'
    have he := lift s ht x Sided.zero eq
    have hl : k s ∈ d.g '' sphere 0 1 := he.symm ▸ (axis x Sided.zero).mpr rfl
    have hq : k s ∈ k '' v.A ∩ k '' v.B := by
      rcases hs' with ha | ha
      · exact d.contacts.subset ⟨⟨s,ha,rfl⟩,image_mono sphere_subset_closedBall hl⟩
      · have hy : k s ∈ k '' v.B := ⟨s,ha,rfl⟩
        exact ⟨Classical.byContradiction fun hn => (hb.symm.subset (d.inside ⟨hy,hn⟩)).2 hl,hy⟩
    obtain ⟨x',hx',e⟩ := along _ hq
    have hp' : (x',Sided.zero) = (x,Sided.zero) :=
      chart.injective (congrArg Subtype.val (e.trans he))
    obtain ⟨⟨a,ha,ea⟩,b,hb',eb⟩ := v.inner hq
    have hxx : x' = x := congrArg Prod.fst hp'
    refine ⟨hxx ▸ hx', ⟨a,ha,?_⟩,b,hb',?_⟩
    · exact (heq _ (v.sa (interior_subset ha)) s ht).mpr ea
    · exact (heq _ (v.sb (interior_subset hb')) s ht).mpr eb
  · intro q hq
    obtain ⟨a,b⟩ := v.cover q hq
    obtain ⟨x,_,hx⟩ := along _ (cross q hq)
    exact ⟨a,b,(x,Sided.zero),(congrArg Subtype.val hx).trans (hk _ (v.sa a))⟩

end Quadrisecants.Separator
