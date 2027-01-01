import Quadrisecants.Angular
import Quadrisecants.Rectangles
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Isolating the ordered angular zeros in the parameter plane

The shear preserves the first coordinate. Pull back a disjoint rectangle
cover along this homeomorphism. Before taking the cover, exclude the
compact class of coincidences with the opposite radial order. This gives a
uniform positive separation of every boundary from all angular coincidences.
-/

noncomputable section
namespace Quadrisecants.Boxes

open Set Metric Angular Rectangles

abbrev Plane := ℝ × ℝ

/-- A closed rectangle in the sheared coordinates, viewed in the parameter plane. -/
def box (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) : Set Plane := H ⁻¹' rect t p

lemma box_compact (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) : IsCompact (box H t p) :=
  H.isCompact_preimage.mpr (rect_compact t p)

lemma box_closed (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) : IsClosed (box H t p) :=
  (box_compact H t p).isClosed

/-- The ambient change of coordinates restricts to a parametrization by
the product of two closed intervals. -/
def boxHomeomorph (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) :
    ↥(box H t p) ≃ₜ ↥(Icc p.1 p.2) × ↥(Icc (-t) t) :=
  ((H.image (box H t p)).trans (Homeomorph.setCongr (H.image_preimage (rect t p)))).trans
    (Homeomorph.Set.prod _ _)

lemma interior_box (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) :
    interior (box H t p) = H ⁻¹' interior (rect t p) :=
  (H.preimage_interior _).symm

lemma frontier_box (H : Plane ≃ₜ Plane) (t : ℝ) (p : Plane) :
    frontier (box H t p) = H ⁻¹' frontier (rect t p) :=
  (H.preimage_frontier _).symm

/-- A disjoint family isolating a distinguished zero class `Z` among
the full compact zero set `S`. All boxes use the same ambient chart. -/
structure BoxCover (Z S : Set Plane) (H : Plane ≃ₜ Plane) (t : ℝ) (F : Set Plane) : Prop where
  first : ∀ x, (H x).1 = x.1
  axis : ∀ z ∈ Z, (H z).2 = 0
  pos : 0 < t
  finite : F.Finite
  ordered : ∀ p ∈ F, p.1 < p.2
  disjoint : F.PairwiseDisjoint (box H t)
  covers : ∀ z ∈ Z, ∃ p ∈ F, z ∈ interior (box H t p)
  hits : ∀ p ∈ F, ∃ z ∈ Z, z ∈ interior (box H t p)
  compact : IsCompact S
  restrict : ∀ p ∈ F, S ∩ box H t p ⊆ Z

variable {Z S F W : Set Plane} {H : Plane ≃ₜ Plane} {t ε : ℝ} {D : Set ℝ}

/-- The full coincidence set misses the boundary of every box. -/
theorem BoxCover.avoids_frontier (h : BoxCover Z S H t F) {p : Plane} (hp : p ∈ F) :
    Disjoint S (frontier (box H t p)) := by
  apply disjoint_left.mpr
  intro z hz hb
  have hm := (box_closed H t p).frontier_subset hb
  obtain ⟨q,hq,hi⟩ := h.covers z (h.restrict p hp ⟨hz,hm⟩)
  by_cases e : p = q
  · subst q
    exact hb.2 hi
  exact disjoint_left.mp (h.disjoint hp hq e) hm (interior_subset hi)

/-- One positive lower bound works simultaneously for all zero-boundary distances. -/
theorem BoxCover.clearance (h : BoxCover Z S H t F) :
    ∃ δ > 0, ∀ p ∈ F, ∀ z ∈ S, ∀ x ∈ frontier (box H t p), δ ≤ dist z x := by
  let B := ⋃ p ∈ F, frontier (box H t p)
  have hB : IsClosed B := h.finite.isClosed_biUnion (fun _ _ => isClosed_frontier)
  have hd : Disjoint S B := by
    apply disjoint_left.mpr
    intro z hz hb
    obtain ⟨p,hp,hb'⟩ := mem_iUnion₂.mp hb
    exact disjoint_left.mp (h.avoids_frontier hp) hz hb'
  obtain ⟨δ,hδ,hs⟩ := hd.exists_thickenings h.compact hB
  refine ⟨δ,hδ,?_⟩
  intro p hp z hz x hx
  apply le_of_not_gt
  intro hlt
  exact disjoint_left.mp hs (mem_thickening_iff.mpr ⟨z,hz,by simpa using hδ⟩)
    (mem_thickening_iff.mpr ⟨x,mem_iUnion₂.mpr ⟨p,hp,hx⟩,hlt⟩)

private lemma pull_back (hH : ∀ x, (H x).1 = x.1) (he : H '' Z = D ×ˢ {0})
    (hc : RectCover D t F) (kS : IsCompact S)
    (hr : ∀ p ∈ F, S ∩ box H t p ⊆ Z) : BoxCover Z S H t F := by
  have haxis (z : Plane) (hz : z ∈ Z) : H z ∈ D ×ˢ {0} := he ▸ mem_image_of_mem H hz
  refine ⟨hH,fun z hz => (haxis z hz).2,hc.pos,hc.finite,fun _ hp => hc.ordered hp,
    ?_,?_,?_,kS,hr⟩
  · intro p hp q hq hne
    exact disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp (hc.disjoint hp hq hne) h₁ h₂
  · intro z hz
    obtain ⟨p,hp,hi⟩ := hc.covers _ (haxis z hz).1
    refine ⟨p,hp,?_⟩
    rw [interior_box,mem_preimage]
    have e : H z = ((H z).1,0) := Prod.ext rfl (haxis z hz).2
    exact e.symm ▸ hi
  · intro p hp
    obtain ⟨x,hx,hi⟩ := hc.hits p hp
    have hm : (x, (0 : ℝ)) ∈ H '' Z := by rw [he]; exact ⟨hx,rfl⟩
    obtain ⟨z,hz,hz'⟩ := hm
    refine ⟨z,hz,?_⟩
    rwa [interior_box,mem_preimage,hz']

private lemma box_subset {p : Plane} (h : rect t p ⊆ H '' W) :
    box H t p ⊆ W := by
  simpa only [H.preimage_image,box] using (Set.preimage_mono (f := H) h)

private lemma disconnected_axis (he : H '' Z = D ×ˢ {0}) (hd : IsTotallyDisconnected Z) :
    IsTotallyDisconnected D := by
  let g := fun x : ℝ => H.symm (x,0)
  have hg : Continuous g := H.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective g := fun x y h => congrArg Prod.fst (H.symm.injective h)
  apply isTotallyDisconnected_of_image hg.continuousOn hi
  have e : g '' D = Z := by
    change (fun x : ℝ => H.symm (x,0)) '' D = Z
    rw [← image_image H.symm (fun x : ℝ => (x,(0 : ℝ))),← prod_singleton,← he,
      H.image_symm,H.preimage_image]
  rwa [e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {γ : ℝ → E} {a b c : ℝ} {I J : Set ℝ}

/-- Remove the reversed radial order by an open restriction in the plane,
even when the compact parameter sets have empty interior. -/
theorem ordered_neighborhood (hf : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hc : c ∈ Icc a b) (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (hd : Disjoint I J) (ki : IsCompact I) (kj : IsCompact J) :
    ∃ V : Set Plane, IsOpen V ∧ orderedZeros γ (γ c) I J ⊆ V ∧
      zeros γ (γ c) I J ∩ V ⊆ orderedZeros γ (γ c) I J := by
  let V := (Prod.swap ⁻¹' orderedZeros γ (γ c) J I)ᶜ
  have k := compact_orderedZeros hf hi hc hJ hI hd.symm kj ki
  refine ⟨V,(k.isClosed.preimage continuous_swap).isOpen_compl,?_,?_⟩
  · intro z hz h
    exact lt_asymm hz.2 h.2
  · rintro z ⟨hz,hV⟩
    refine ⟨hz,?_⟩
    have hne : z.1 ≠ z.2 := fun e => hd.notMem_of_mem_left hz.1.1 (e.symm ▸ hz.1.2)
    have hr := radii_ne hi hc (hI hz.1.1) (hJ hz.1.2) hne hz.2
    exact lt_of_not_ge fun h => hV ⟨⟨⟨hz.1.2,hz.1.1⟩,hz.2.symm⟩,h.lt_of_ne hr⟩

/-- Enclose the actual ordered zeros in any prescribed open neighborhood.
The common vertical half-height in the shear chart can be arbitrarily small. -/
theorem orderedZeros_boxes (hf : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hc : c ∈ Icc a b) (hk : Local.marked (γ '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (hd : Disjoint I J) (ki : IsCompact I) (kj : IsCompact J)
    (hW : IsOpen W) (hz : orderedZeros γ (γ c) I J ⊆ W) (hε : 0 < ε) :
    ∃ H t F, t < ε ∧ BoxCover (orderedZeros γ (γ c) I J) (zeros γ (γ c) I J) H t F ∧
      ∀ p ∈ F, box H t p ⊆ W := by
  obtain ⟨V,hV,hsub,hr⟩ := ordered_neighborhood hf hi hc hI hJ hd ki kj
  obtain ⟨H,hH,D,kD,he⟩ := straighten_orderedZeros hf hi hc hk hI hJ hd ki kj
  have ha : D ×ˢ ({0} : Set ℝ) ⊆ H '' (V ∩ W) := by
    rw [← he]
    exact image_mono (subset_inter hsub hz)
  obtain ⟨t,F,ht,hc',hs⟩ := exists_thin_rectangles kD (H.isOpen_image.mpr (hV.inter hW))
    (fun _ hx => ha ⟨hx,rfl⟩) hε
  have hb (p) (hp : p ∈ F) : box H t p ⊆ V ∩ W := box_subset (hs p hp)
  refine ⟨H,t,F,ht,pull_back hH he hc' (compact_zeros hf hi hc hI hJ ki kj) ?_,
    fun p hp => (hb p hp).trans inter_subset_right⟩
  exact fun p hp _ hx => hr ⟨hx.1,(hb p hp hx.2).1⟩

/-- It suffices to know total disconnectedness on the first parameter line. -/
theorem orderedZeros_disconnected_of_projection (hi : InjOn γ (Icc a b))
    (hc : c ∈ Icc a b) (hk : Local.marked (γ '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c) (hd : Disjoint I J)
    (hproj : IsTotallyDisconnected (Prod.fst '' orderedZeros γ (γ c) I J)) :
    IsTotallyDisconnected (orderedZeros γ (γ c) I J) := by
  intro T hs hT x hx y hy
  apply (injective_projections hi hc hk hI hJ hd).1 (hs hx).1 (hs hy).1
  exact hproj _ (image_mono hs) (hT.image _ continuous_fst.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- For totally disconnected ordered zeros, fit each box in a prescribed
member of an open cover. Both the original and sheared diameters are small:
the auxiliary balls are imposed in the original parameter plane. -/
theorem orderedZeros_small_boxes {ι : Type*} {U : ι → Set Plane}
    (hf : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hc : c ∈ Icc a b) (hk : Local.marked (γ '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (hd : Disjoint I J) (ki : IsCompact I) (kj : IsCompact J)
    (htd : IsTotallyDisconnected (orderedZeros γ (γ c) I J))
    (hU : ∀ i, IsOpen (U i)) (hz : ∀ z ∈ orderedZeros γ (γ c) I J, ∃ i, z ∈ U i)
    (hε : 0 < ε) :
    ∃ H t F, t < ε ∧ BoxCover (orderedZeros γ (γ c) I J) (zeros γ (γ c) I J) H t F ∧
      ∀ p ∈ F, Metric.diam (box H t p) < ε ∧ Metric.diam (rect t p) < ε ∧
        ∃ i, box H t p ⊆ U i := by
  obtain ⟨V,hV,hsub,hr⟩ := ordered_neighborhood hf hi hc hI hJ hd ki kj
  obtain ⟨H,hH,D,kD,he⟩ := straighten_orderedZeros hf hi hc hk hI hJ hd ki kj
  let T := fun j : ι × Plane => (V ∩ U j.1) ∩ ball j.2 (ε / 4)
  have hT : ∀ j, IsOpen (H '' T j) := fun j =>
    H.isOpen_image.mpr ((hV.inter (hU j.1)).inter isOpen_ball)
  have hq : 0 < ε / 4 := by linarith
  have hcover (x : ℝ) (hx : x ∈ D) : ∃ j, (x, (0 : ℝ)) ∈ H '' T j := by
    have hm : (x, (0 : ℝ)) ∈ H '' orderedZeros γ (γ c) I J := by
      rw [he]
      exact ⟨hx,rfl⟩
    obtain ⟨z,hz',he'⟩ := hm
    obtain ⟨i,hi'⟩ := hz z hz'
    exact ⟨(i,z),z,⟨⟨hsub hz',hi'⟩,mem_ball_self hq⟩,he'⟩
  obtain ⟨t,F,ht,hc',hs⟩ := exists_small_rectangles kD (disconnected_axis he htd) hT hcover hε
  have hb (p) (hp : p ∈ F) : ∃ j, box H t p ⊆ T j :=
    (hs p hp).2.imp fun _ h => box_subset h
  refine ⟨H,t,F,ht,pull_back hH he hc' (compact_zeros hf hi hc hI hJ ki kj) ?_,?_⟩
  · intro p hp z h
    obtain ⟨j,hj⟩ := hb p hp
    exact hr ⟨h.1,(hj h.2).1.1⟩
  · intro p hp
    obtain ⟨j,hj⟩ := hb p hp
    refine ⟨?_,(hs p hp).1,j.1,fun _ h => (hj h).1.2⟩
    exact ((Metric.diam_mono (hj.trans inter_subset_right) isBounded_ball).trans
      (Metric.diam_ball hq.le)).trans_lt (by linarith)

end Quadrisecants.Boxes
