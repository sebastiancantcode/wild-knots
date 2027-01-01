import Quadrisecants.BoundaryGrid

/-! The finer stage removes a nonempty finite family of cores from
each disk chart of the coarser stage. -/

namespace Quadrisecants.BoundaryGrid.Stage.Refines
open Set Metric

variable {S : Type*} [TopologicalSpace S] {K : Set S} {D E : Stage K}

theorem membership (h : D.Refines E) (j : E.ι) :
    let W := (E.disk j).f '' ball 0 1
    ∃ F : Finset D.ι, F.Nonempty ∧
      (∀ i ∈ F, (D.disk i).outer ⊆ (E.disk j).inner) ∧
        D.region ∩ W = W \ (⋃ i ∈ F, (D.disk i).core) := by
  classical
  let _ := Fintype.ofFinite D.ι
  intro W
  let F := Finset.univ.filter fun i => (D.disk i).outer ⊆ (E.disk j).inner
  have mem {x : S} {i : D.ι} (hx : x ∈ (D.disk i).outer) (hj : x ∈ (E.disk j).outer) :
      i ∈ F := by
    obtain ⟨l, hl⟩ := h i
    have eq : l = j := by
      by_contra ne
      exact disjoint_left.mp (E.disjoint ne) ((E.disk l).inner_outer (hl hx)) hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hl⟩
  refine ⟨F, ?_, fun _ hi => (Finset.mem_filter.mp hi).2, ?_⟩
  · obtain ⟨x, hx, hj⟩ := E.hit j
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover hx)
    exact ⟨i, mem ((D.disk i).inner_outer hi) ((E.disk j).inner_outer hj)⟩
  · ext x
    constructor
    · rintro ⟨hx, hw⟩
      refine ⟨hw, fun hbad => ?_⟩
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hbad
      exact hx (mem_iUnion.mpr ⟨i, hi⟩)
    · rintro ⟨hw, hx⟩
      refine ⟨fun hbad => ?_, hw⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
      have hj : x ∈ (E.disk j).outer := image_mono ball_subset_closedBall hw
      exact hx (mem_iUnion₂.mpr ⟨i, mem ((D.disk i).core_outer hi) hj, hi⟩)

end Quadrisecants.BoundaryGrid.Stage.Refines
