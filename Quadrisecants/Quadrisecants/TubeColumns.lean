import Quadrisecants.Columns
import Mathlib.Topology.Compactness.LocallyCompact

namespace Quadrisecants.Columns

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [T2Space T]

omit [NormedSpace ℝ E] [T2Space T] in
private theorem compact_radii {C D : Set T} {p q : T → E}
    (hC : IsCompact C) (hD : IsOpen D) (hs : C ⊆ D)
    (hp : ContinuousOn p D) (hq : ContinuousOn q D)
    (hr : ∀ i ∈ C, 0 < ‖q i‖) (h : ∀ i ∈ C, ‖q i‖ < ‖p i‖) :
    ∃ B, IsCompact B ∧ C ⊆ interior B ∧ B ⊆ D ∧
      (∀ i ∈ B, 0 < ‖q i‖) ∧ ∀ i ∈ B, ‖q i‖ < ‖p i‖ := by
  let A := {r : ℝ × ℝ | 0 < r.1} ∩ {r : ℝ × ℝ | r.1 < r.2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)
  obtain ⟨B,hB,hCB,hBA⟩ := exists_compact_between hC
    ((hq.norm.prodMk hp.norm).isOpen_inter_preimage hD hA)
    (fun i hi => ⟨hs hi,hr i hi,h i hi⟩)
  exact ⟨B,hB,hCB,hBA.trans inter_subset_left,fun _ i => (hBA i).2.1,
    fun _ i => (hBA i).2.2⟩

/-- A compact family of ordered coincidences has a common column height and
an open neighborhood in the ambient parameter space. The entire column
lies in the local target and all hits of the full closed set lie in its
middle half. -/
theorem tube_columns {C D : Set T} {K L U : Set E} {p q : T → E}
    (hC : IsCompact C) (hD : IsOpen D) (hs : C ⊆ D) (hz : C ⊆ coincidences p q)
    (hL : IsClosed L) (h0 : 0 ∈ L) (hk : Local.marked K = ∅)
    (hU : IsOpen U) (hu : 0 ∈ U) (hloc : U ∩ L ⊆ K)
    (hp : ContinuousOn p D) (hq : ContinuousOn q D)
    (hpK : ∀ i ∈ D, p i ∈ K) (hqK : ∀ i ∈ D, q i ∈ K)
    (hr : ∀ i ∈ C, 0 < ‖q i‖) (h : ∀ i ∈ C, ‖q i‖ < ‖p i‖) :
    ∃ (V : Set T) (η : ℝ), IsOpen V ∧ C ⊆ V ∧ V ⊆ D ∧ η ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i ∈ V, η < ‖q i‖ ∧ ‖q i‖ < ‖p i‖) ∧
      (∀ i ∈ V, ∀ z ∈ Icc (-η) η, point (p i) (q i) z ∈ U) ∧
      (∀ i ∈ V, ∀ z ∈ Icc (-η) η, point (p i) (q i) z ∈ L → |z| < η / 2) := by
  obtain ⟨B,hB,hCB,bd,hrB,hBord⟩ := compact_radii hC hD hs hp hq hr h
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have cp : Continuous (fun i : B => p i) :=
    hp.comp_continuous continuous_subtype_val (fun i => bd i.property)
  have cq : Continuous (fun i : B => q i) :=
    hq.comp_continuous continuous_subtype_val (fun i => bd i.property)
  obtain ⟨W,η,box⟩ := boxes_of_marked_empty hL h0 hk hU hu hloc cp cq
    (fun i => hpK i (bd i.property)) (fun i => hqK i (bd i.property))
    (fun i => hrB _ i.property) (fun i => hBord _ i.property)
  obtain ⟨V,hV,eq⟩ := isOpen_induced_iff.mp box.isOpen
  let j (i : T) (hi : i ∈ interior B ∩ V) : B := ⟨i,interior_subset hi.1⟩
  have lift (i : T) (hi : i ∈ interior B ∩ V) : j i hi ∈ W := by
    rw [← eq]
    exact hi.2
  refine ⟨interior B ∩ V,η,isOpen_interior.inter hV,?_,fun _ hi => bd (interior_subset hi.1),
    box.height,fun i hi => box.old_heights (j i hi) (lift i hi),
    fun i hi => box.inside (j i hi) (lift i hi),?_⟩
  · intro i hi
    let a : B := ⟨i,interior_subset (hCB hi)⟩
    have ha : a ∈ W := @box.covers a (hz hi)
    rw [← eq] at ha
    exact ⟨hCB hi,ha⟩
  · intro i hi z hz hLz
    apply box.clearance (j i hi) (lift i hi) z
    exact (mem_hits (p := fun i : B => p i) (q := fun i : B => q i)
      (i := j i hi) (z := z) (L := L) (η := η)).mpr ⟨hz,hLz⟩

end Quadrisecants.Columns
