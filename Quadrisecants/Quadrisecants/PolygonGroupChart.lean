import Quadrisecants.PolygonGroupPath
import Quadrisecants.AffinePath

/-! Open convex charts in the ambient space. Compactness allows an
entire straight edge to be included in a single chart. Subdivision
of arbitrary paths gives surjectivity of the polygonal realization. -/

namespace Quadrisecants.PolygonGroup
open Set Metric Trace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {x y : U}

structure Chart (U : Set E) where
  center : U
  V : Set E
  op : IsOpen V
  cv : Convex ℝ V
  sub : V ⊆ U
  mem : center.val ∈ V

namespace Chart

def dom (i : Chart U) : Set U := Subtype.val ⁻¹' i.V

theorem opens (i : Chart U) : IsOpen i.dom := i.op.preimage continuous_subtype_val

theorem cover (op : IsOpen U) (x : U) : ∃ i : Chart U, x ∈ i.dom := by
  obtain ⟨r, hr, s⟩ := Metric.isOpen_iff.mp op _ x.property
  exact ⟨⟨x, ball x.val r, isOpen_ball, convex_ball _ _, s, mem_ball_self hr⟩, mem_ball_self hr⟩

theorem contains (op : IsOpen U) (h : Edge x y) :
    ∃ i : Chart U, x ∈ i.dom ∧ y ∈ i.dom ∧ ∀ t, h.path t ∈ i.dom := by
  have compact : IsCompact (segment ℝ x.val y.val) := by
    rw [← Path.range_segment]
    exact isCompact_range (Path.segment _ _).continuous
  obtain ⟨r, hr, sub⟩ := compact.exists_thickening_subset_open op h
  have incl := self_subset_thickening hr (segment ℝ x.val y.val)
  have hx := incl (left_mem_segment ..)
  have hy := incl (right_mem_segment ..)
  have cv := (convex_segment (𝕜 := ℝ) x.val y.val).thickening r
  exact ⟨⟨x, _, isOpen_thickening, cv, sub, hx⟩, hx, hy, h.stays cv hx hy⟩

end Chart

theorem Class.surjective (op : IsOpen U) :
    Function.Surjective (Class.realize (x := x) (y := y)) := by
  intro p
  obtain ⟨i, hi⟩ := Chart.cover op x
  obtain ⟨j, hj⟩ := Chart.cover op y
  refine chart_induction Chart.opens (Chart.cover op)
    (fun {_ _} r {_ _} _ _ => ∃ w, Class.realize w = r) ?_ ?_ ?_ p hi hj
  · exact fun _ _ => ⟨Class.nil _, rfl⟩
  · intro a b q l ha hb hq
    let e : Edge a b := Edge.of_convex l.cv l.sub ha hb
    exact ⟨Class.edge e, eq_of_convex l.cv l.sub e.path q (e.stays l.cv ha hb) hq⟩
  · rintro a b c s t i j k ha hb hc ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u.trans v, Class.realize_trans u v⟩

end
end Quadrisecants.PolygonGroup
