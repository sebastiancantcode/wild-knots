import Quadrisecants.SecantPatch
import Quadrisecants.SecantHomotopy
import Quadrisecants.ProperBox

/-! The actual map on the box and its two deformations. -/

namespace Quadrisecants.Family.Patch
open Set Columns
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} (P : Patch w L U)

def solid : Set (Base × ℝ) := P.R.base ×ˢ Icc (-P.η) P.η

def mapPoint (_ : Patch w L U) (v : Base × ℝ) : E :=
  point (w.p.point v.1) (w.q.point v.1) v.2

theorem compact : IsCompact P.solid := P.R.compact.prod isCompact_Icc

theorem interior_solid :
    interior P.solid = interior P.R.base ×ˢ Ioo (-P.η) P.η := by
  rw [solid,interior_prod_eq,interior_Icc]

theorem maps : MapsTo P.mapPoint P.solid U := fun _ e => P.inside _ e.1 _ e.2

theorem cont : ContinuousOn P.mapPoint P.solid := by
  rw [continuousOn_iff_continuous_domRestrict]
  have cp : Continuous (fun v : P.solid => w.p.point v.val.1) :=
    w.p.cp.comp_continuous continuous_subtype_val.fst fun v => P.sub v.property.1
  have cq : Continuous (fun v : P.solid => w.q.point v.val.1) :=
    w.q.cp.comp_continuous continuous_subtype_val.fst fun v => P.sub v.property.1
  exact Secant.column_continuous cp.norm cq.norm continuous_subtype_val.snd cp cq
    (fun v => (P.order _ v.property.1).2)

theorem zero_iff {v} (hv : v ∈ P.solid) :
    P.mapPoint v = 0 ↔ v.2 = 0 ∧ diff w.p w.q v.1 = 0 := by
  have h := P.order _ hv.1
  rw [diff_zero w.p w.q (P.sub hv.1)]
  exact point_zero_iff (P.height.1.trans h.1) h.2
    ((neg_lt_neg P.height.2).trans_le hv.2.1) (hv.2.2.trans_lt h.1)

theorem edge_mem {v} (hv : v ∈ frontier P.solid) : v ∈ P.solid :=
  P.compact.isClosed.frontier_subset hv

theorem edge_ne {v} (hv : v ∈ frontier P.solid) : P.mapPoint v ≠ 0 := by
  intro e
  have a := P.edge_mem hv
  obtain ⟨hz,hd⟩ := (P.zero_iff a).mp e
  apply hv.2
  rw [P.interior_solid]
  exact ⟨P.index.inside _ a.1 hd,by rw [hz]; exact ⟨neg_lt_zero.mpr P.height.1,P.height.1⟩⟩

theorem compact_edge : IsCompact (frontier P.solid) :=
  P.compact.of_isClosed_subset isClosed_frontier P.compact.isClosed.frontier_subset

theorem target :
    ∃ B : Set E, IsOpen B ∧ 0 ∈ B ∧ ∀ O ⊆ B, IsOpen O →
      IsOpen (P.solid ∩ P.mapPoint ⁻¹' O) ∧ IsProperMap (restricted P.mapPoint P.solid O) := by
  have k := P.compact_edge.image_of_continuousOn
    (P.cont.mono P.compact.isClosed.frontier_subset)
  refine ⟨_,k.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,e⟩
    exact P.edge_ne hx e
  · intro O hs ho
    exact ⟨isOpen_on_preimage P.cont ho (fun x hx h => hs h ⟨x,hx,rfl⟩),
      proper_on_preimage P.compact P.cont⟩

end
end Quadrisecants.Family.Patch

