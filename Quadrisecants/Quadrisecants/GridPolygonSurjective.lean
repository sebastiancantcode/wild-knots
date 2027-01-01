import Quadrisecants.GridPolygon
import Quadrisecants.GridSupports
import Quadrisecants.GridSpaceFace
import Quadrisecants.PolygonGroupChart

/-! Within a convex neighborhood of a segment, join its rounded endpoints
by a grid chain. The two endpoint corrections cancel on cycles. -/

namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Set Finsupp Filter Metric
noncomputable section

variable {n : ℕ} {U V K : Set Space} {x y : Space}

theorem unit_supported {A : Type*} {C : A → Set Space} {a : A} (h : C a ⊆ U) :
    SupportedIn C U (single a (1 : ℤ)) := by
  intro i hi
  by_cases e : i = a
  · exact e.symm ▸ h
  · exact (hi (single_eq_of_ne e)).elim

def Inside (n : ℕ) (K U : Set Space) : Prop :=
  ∀ p, (cell n p ∩ K).Nonempty → cell n p ⊆ U

theorem Inside.mono {T : Set Space} (h : Inside n K U) (s : T ⊆ K) : Inside n T U :=
  fun p ⟨x,hp,hx⟩ => h p ⟨x,hp,s hx⟩

theorem inside_eventually (hk : IsCompact K) (ou : IsOpen U) (s : K ⊆ U) :
    ∀ᶠ n in atTop, Inside n K U :=
  eventually_atTop.2 (cells_inside hk ou s)

theorem Inside.join (h : Inside n K U) (pc : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ w, SupportedIn (edgeCell n) U w ∧
      edgeBoundary w = single (locate n x) 1 - single (locate n y) 1 := by
  let L := (supportSubgroup (edgeCell n) U).map edgeBoundary.toAddMonoidHom
  let d := QuotientAddGroup.mk' L
  have step : ∀ f : Face, (K ∩ (cell n f.2 ∩ cell n (below f))).Nonempty →
      d (single f.2 1) = d (single (below f) 1) := by
    rintro ⟨a,p⟩ ⟨z,hz,_,hb⟩
    symm
    rw [← sub_eq_zero,← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨single (a,below (a,p)) 1,unit_supported
      ((edgeCell_cell n _).trans (h _ ⟨z,hb,hz⟩)),?_⟩
    exact (edgeBoundary_single _ _).trans (by rw [tip_below])
  have e := cubes_eq_of_preconnected (v := fun p => d (single p 1)) step pc
    ⟨x,mem_locate n x,hx⟩ ⟨y,mem_locate n y,hy⟩
  change d _ = d _ at e
  rw [← sub_eq_zero,← map_sub] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e

def cone (a : Space) : (Space →₀ ℤ) →ₗ[ℤ] PolygonGroup.Chain Space :=
  lmapDomain ℤ ℤ (fun z => (z,a))

theorem convex_reduce (cv : Convex ℝ V) (sv : V ⊆ U) {a : Space} (ha : a ∈ V)
    {c : PolygonGroup.Chain Space} (hc : PolygonGroup.Supported V c) :
    PolygonGroup.reduce U c = PolygonGroup.reduce U (cone a (PolygonGroup.boundary c)) := by
  rw [PolygonGroup.reduce_eq]
  let d := (LinearMap.id - (cone a).comp PolygonGroup.boundary).toAddMonoidHom
  apply mem_of_units d _ (w := c)
  rintro ⟨u,v⟩ h
  have hu := hc (u,v) h (left_mem_segment ..)
  have hv := hc (u,v) h (right_mem_segment ..)
  change single (u,v) 1 - cone a (PolygonGroup.boundary (single (u,v) 1)) ∈ _
  convert triangle cv sv hu hv ha using 1
  simp only [PolygonGroup.boundary_single,cone,map_sub,lmapDomain_apply,mapDomain_single,
    PolygonGroup.face]
  abel

def bridge (n : ℕ) : (Space →₀ ℤ) →ₗ[ℤ] PolygonGroup.Chain Space :=
  lmapDomain ℤ ℤ (fun z => (vertex n (locate n z),z))

def lifts (n : ℕ) (U : Set Space) : AddSubgroup (PolygonGroup.Chain Space) where
  carrier := {c | ∃ w, SupportedIn (edgeCell n) U w ∧
    edgeBoundary w = lmapDomain ℤ ℤ (locate n) (PolygonGroup.boundary c) ∧
    PolygonGroup.reduce U (realize n w) =
      PolygonGroup.reduce U (c + bridge n (PolygonGroup.boundary c))}
  zero_mem' := ⟨0,SupportedIn.zero _ _,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨w,hw,wb,we⟩ ⟨v,hv,vb,ve⟩
    refine ⟨w+v,hw.add hv,by rw [map_add,wb,vb,map_add,map_add],?_⟩
    rw [map_add,map_add,we,ve,← map_add,map_add PolygonGroup.boundary,map_add (bridge n)]
    congr 1
    abel
  neg_mem' := by
    rintro a ⟨w,hw,wb,we⟩
    refine ⟨-w,hw.neg,by rw [map_neg,wb,map_neg,map_neg],?_⟩
    rw [map_neg,map_neg,we,← map_neg,map_neg PolygonGroup.boundary,map_neg (bridge n),neg_add]

theorem lift_unit (op : IsOpen U) (h : segment ℝ x y ⊆ U) :
    ∀ᶠ n in atTop, single (x,y) 1 ∈ lifts n U := by
  have hk : IsCompact (segment ℝ x y) := by
    rw [← Path.range_segment]
    exact isCompact_range (Path.segment _ _).continuous
  obtain ⟨r,hr,sub⟩ := hk.exists_thickening_subset_open op h
  have incl := self_subset_thickening hr (segment ℝ x y)
  have cv := (convex_segment (𝕜 := ℝ) x y).thickening r
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  filter_upwards [inside_eventually hk isOpen_thickening incl] with n hn
  obtain ⟨w,hw,wb⟩ := hn.join (convex_segment x y).isPreconnected hx hy
  refine ⟨w,hw.mono sub,?_,?_⟩
  · simp only [wb,PolygonGroup.boundary_single,map_sub,lmapDomain_apply,mapDomain_single]
  have near (z : Space) (hz : z ∈ segment ℝ x y) :
      segment ℝ (vertex n (locate n z)) z ⊆ thickening r (segment ℝ x y) :=
    cv.segment_subset (hn _ ⟨z,mem_locate n z,hz⟩ (edgeCell_cell n (.x,locate n z) (start_mem n (.x,locate n z)))) (incl hz)
  have hs : PolygonGroup.Supported (thickening r (segment ℝ x y))
      (single (x,y) 1 + bridge n (PolygonGroup.boundary (single (x,y) 1))) := by
    simp only [PolygonGroup.boundary_single,bridge,map_sub,lmapDomain_apply,mapDomain_single]
    exact (PolygonGroup.Supported.single incl _).add
      ((PolygonGroup.Supported.single (near x hx) _).sub
        (PolygonGroup.Supported.single (near y hy) _))
  rw [convex_reduce cv sub (incl hx) (supported hw),convex_reduce cv sub (incl hx) hs]
  congr 2
  simp only [boundary_realize,wb,PolygonGroup.boundary_single,bridge,map_add,map_sub,
    lmapDomain_apply,mapDomain_single]
  abel

theorem surjective (op : IsOpen U) {c : PolygonGroup.Chain Space}
    (hc : c ∈ PolygonGroup.cycles U) :
    ∀ᶠ n in atTop, ∃ w, SupportedIn (edgeCell n) U w ∧ edgeBoundary w = 0 ∧
      PolygonGroup.reduce U (realize n w) = PolygonGroup.reduce U c := by
  have ev : ∀ᶠ n in atTop, ∀ i ∈ c.support, single i 1 ∈ lifts n U :=
    (c.support.eventually_all).mpr fun i hi => lift_unit op (hc.1 i (mem_support_iff.mp hi))
  filter_upwards [ev] with n hn
  have e : c ∈ lifts n U := mem_of_units (AddMonoidHom.id _) _ (w := c)
    (fun i hi => hn i (mem_support_iff.mpr hi))
  obtain ⟨w,hw,wb,we⟩ := e
  exact ⟨w,hw,by simpa [hc.2] using wb,by simpa [hc.2] using we⟩

end
end Quadrisecants.LiftedSplit.Grid.Polygon

