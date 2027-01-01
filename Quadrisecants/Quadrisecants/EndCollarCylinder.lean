import Quadrisecants.EndCollarInterior

/-!
# Straight charts and normal radii at the cuts

The same local calculation applies to an open cylindrical neighborhood
of a straight arc and to the half-cylinder at an attachment point. In
both cases the punctured chart retracts onto a meridian.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Filter Trace
open scoped Topology ContinuousMap
noncomputable section

variable {Y : Type*} [MetricSpace Y] {y : Y} {T K : Set Y} {D : Set ℝ}

def NormalChart (T : Set Y) (y : Y) (D : Set ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph (ℂ × ℝ) Y, (0,0) ∈ e.source ∧ e (0,0) = y ∧
    ∀ᶠ q in 𝓝 ((0,0) : ℂ × ℝ), e q ∈ T ↔ q.1 ≠ 0 ∧ q.2 ∈ D

theorem NormalChart.sdiff (h : NormalChart T y D) {C : Set Y} (cc : IsClosed C)
    (hy : y ∉ C) : NormalChart (T \ C) y D := by
  obtain ⟨e,src,rfl,rule⟩ := h
  refine ⟨e,src,rfl,?_⟩
  filter_upwards [rule,(e.continuousAt src).preimage_mem_nhds
    (cc.isOpen_compl.mem_nhds hy)] with q hq free
  exact ⟨fun h => hq.mp h.1,fun h => ⟨hq.mpr h,free⟩⟩

theorem NormalChart.region (h : NormalChart T y D) (cv : Convex ℝ D) (hd : 0 ∈ D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ ball y δ ∧ IsPathConnected (T ∩ V) ∧
      ∀ z : ↥(T ∩ V), Nonempty (FundamentalGroup ↥(T ∩ V) z ≃* Multiplicative ℤ) := by
  obtain ⟨e,src,rfl,rule⟩ := h
  have n := (e.continuousAt src).preimage_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds src) (inter_mem n rule))
  rw [← ball_prod_same] at sub
  let Q := ball (0 : ℂ) r ×ˢ ball (0 : ℝ) r
  let A := ball (0 : ℂ) r \ {0}
  let B := ball (0 : ℝ) r ∩ D
  have b0 : (0 : ℝ) ∈ B := ⟨mem_ball_self hr,hd⟩
  have sq : Q ⊆ e.source := fun _ hq => (sub hq).1
  have eq : e '' (A ×ˢ B) = T ∩ e '' Q := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      have qQ : q ∈ Q := ⟨hq.1.1,hq.2.1⟩
      exact ⟨(sub qQ).2.2.mpr ⟨hq.1.2,hq.2.2⟩,mem_image_of_mem e qQ⟩
    · rintro ⟨hz,q,hq,rfl⟩
      have code := (sub hq).2.2.mp hz
      exact ⟨q,⟨⟨hq.1,code.1⟩,⟨hq.2,code.2⟩⟩,rfl⟩
  let a := e.homeomorphOfImageSubsetSource
    (show A ×ˢ B ⊆ e.source from fun _ hq => sq ⟨hq.1.1,hq.2.1⟩) eq
  let b := a.symm.trans (Homeomorph.Set.prod A B)
  have v : IsOpen (e '' Q) :=
    (e.isOpen_image_iff_of_subset_source sq).mpr (isOpen_ball.prod isOpen_ball)
  refine ⟨e '' Q,v,mem_image_of_mem e ⟨mem_ball_self hr,mem_ball_self hr⟩,
    image_subset_iff.mpr (fun _ hq => (sub hq).2.1),?_⟩
  obtain ⟨p⟩ := PuncturedFree.punctured isOpen_ball (convex_ball (0 : ℂ) r) (mem_ball_self hr)
  let _ : PathConnectedSpace ↥A := isPathConnected_iff_pathConnectedSpace.mp
    (PuncturedFree.connected p)
  let _ : ContractibleSpace ↥B := ((convex_ball (0 : ℝ) r).inter cv).contractibleSpace ⟨0,b0⟩
  refine ⟨isPathConnected_iff_pathConnectedSpace.mpr b.symm.pathConnectedSpace,?_⟩
  let f := b.toHomotopyEquiv.trans (VanKampen.includeSlice ↥A (⟨0,b0⟩ : B)).symm
  exact fun z => ⟨(VanKampen.induced f z).trans (PuncturedFree.cyclic p (f z))⟩

theorem fg_cyclic {G : Type*} [Group G] (iso : Nonempty (G ≃* Multiplicative ℤ)) :
    Group.FG G :=
  Group.fg_of_surjective (f := iso.some.symm.toMonoidHom) iso.some.symm.surjective

theorem NormalChart.charts (h : NormalChart T y D) (cv : Convex ℝ D) (hd : 0 ∈ D) :
    ChartsAt T y := by
  intro δ hδ
  obtain ⟨V,op,mem,sub,pc,cyc⟩ := h.region cv hd δ hδ
  let S := (Subtype.val : T → Y) ⁻¹' V
  let e := (IsEmbedding.subtypeVal.homeomorphImage S).trans
    (Homeomorph.setCongr (Subtype.image_preimage_coe T V))
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  let _ := e.symm.pathConnectedSpace
  refine ⟨V,op,mem,sub,?_,by infer_instance⟩
  apply Contained.small
  apply Contained.of_range
  intro x
  have fg := fg_cyclic ⟨(VanKampen.induced e.toHomotopyEquiv x).trans (cyc (e x)).some⟩
  exact Group.fg_of_surjective (hG := fg) (FundamentalGroup.map
    (ContinuousMap.subtypeVal S) x).rangeRestrict_surjective

theorem NormalChart.finiteAt (h : NormalChart Kᶜ y univ) : FiniteAt K y := by
  apply finiteAt_of_regions
  intro ε hε
  obtain ⟨V,op,mem,sub,_,cyc⟩ := h.region convex_univ (mem_univ _) ε hε
  rw [inter_comm,← sdiff_eq] at cyc
  refine ⟨V,V,op.interior_eq.symm ▸ mem,sub,Subset.rfl,fun z => ?_⟩
  exact Group.fg_of_surjective (hG := fg_cyclic (cyc z)) (FundamentalGroup.map
    (ContinuousMap.inclusion (Subset.rfl : V \ K ⊆ V \ K)) z).rangeRestrict_surjective

end
end Quadrisecants.EndCollar
