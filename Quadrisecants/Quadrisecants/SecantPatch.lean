import Quadrisecants.Window
import Quadrisecants.TubeColumns

namespace Quadrisecants.Family

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L U : Set E}

/-- A rectangle of nonzero winding with a common column height.
The hits of the closed set lie on a graph in the middle half of the box. -/
structure Patch (w : Window K) (L U : Set E) where
  R : Rect
  η : ℝ
  height : η ∈ Ioo (0 : ℝ) 1
  core : w.C ⊆ interior R.base
  sub : R.base ⊆ w.D
  index : Index (diff w.p w.q) R
  order : ∀ i ∈ R.base, η < ‖w.q.point i‖ ∧ ‖w.q.point i‖ < ‖w.p.point i‖
  inside : ∀ i ∈ R.base, ∀ z ∈ Icc (-η) η, Columns.point (w.p.point i) (w.q.point i) z ∈ U
  clearance : ∀ i ∈ R.base, ∀ z ∈ Icc (-η) η,
    Columns.point (w.p.point i) (w.q.point i) z ∈ L → |z| < η / 2
  graph : Columns.HeightGraph (Columns.hits (fun i : R.base => w.p.point i)
    (fun i : R.base => w.q.point i) η L)

/-- Locate the rectangle after choosing the tube, so that the entire
rectangle inherits the uniform bounds. -/
theorem Window.patch (w : Window K) (hL : IsClosed L) (h0 : 0 ∈ L)
    (hk : Local.marked K = ∅) (hU : IsOpen U) (hu : 0 ∈ U)
    (hloc : U ∩ L ⊆ K) : Nonempty (Patch w L U) := by
  obtain ⟨V, η, hV, hCV, _, hη, ord, ins, clr⟩ := Columns.tube_columns
    w.compact w.domain w.sub w.same hL h0 hk hU hu hloc w.p.cp w.q.cp w.p.mem w.q.mem
    (fun i hi => w.q.pos i (w.sub hi)) w.order
  obtain ⟨R, core, hR, ind⟩ := w.locate V hV hCV
  have rv : R.base ⊆ V := hR.trans inter_subset_left
  have rd : R.base ⊆ w.D := hR.trans inter_subset_right
  refine ⟨⟨R, η, hη, core, rd, ind, fun i hi => ord i (rv hi),
    fun i hi => ins i (rv hi), fun i hi => clr i (rv hi), ?_⟩⟩
  let _ : CompactSpace R.base := isCompact_iff_compactSpace.mp R.compact
  exact (Columns.graph_on_base (p := fun i : R.base => w.p.point i)
    (q := fun i : R.base => w.q.point i) hL hk hloc
    (w.p.cp.comp_continuous continuous_subtype_val (fun i => rd i.property))
    (w.q.cp.comp_continuous continuous_subtype_val (fun i => rd i.property))
    (fun i => w.p.mem i (rd i.property)) (fun i => w.q.mem i (rd i.property))
    (fun i => (ord i (rv i.property)).2) hη.1 (fun i => (ord i (rv i.property)).1)
    (fun i => ins i (rv i.property))).1

end Quadrisecants.Family
