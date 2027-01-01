import Quadrisecants.Universal
import Quadrisecants.AxisCover
import Quadrisecants.Boxes

/-! Both radial classes of a crossing in one sheared coordinate system. -/

namespace Quadrisecants

open Set Angular Local Boxes

private theorem enclose_class {Z A V : Set Plane} {H : Plane ≃ₜ Plane} {ε : ℝ}
    (hZ : IsCompact Z) (hA : IsCompact A) (hV : IsOpen V)
    (hAV : A ⊆ V) (hr : Z ∩ V ⊆ A)
    (hfst : ∀ x, (H x).1 = x.1) (ha : ∀ z ∈ A, H z = (z.1, 0)) (hε : 0 < ε) :
    ∃ t F, t < ε ∧ BoxCover A Z H t F ∧ ∀ p ∈ F, box H t p ⊆ V := by
  obtain ⟨F,t,ht,hc,_,hs,_⟩ := AxisCover.exists_intervals_and_rectangles
    (hA.image continuous_fst) isOpen_univ (subset_univ _)
    (H.isOpen_image.mpr hV) (by rintro _ ⟨z,hz,rfl⟩; exact ⟨z,hAV hz,ha z hz⟩) hε
  have sub (p) (hp : p ∈ F) : box H t p ⊆ V := by
    simpa only [H.preimage_image, box] using Set.preimage_mono (f := H) (hs p hp).2.2
  have inside (z) (hz : z ∈ A) (p : Plane) :
      z ∈ interior (box H t p) ↔ (z.1,(0:ℝ)) ∈ interior (Rectangles.rect t p) := by
    rw [interior_box, mem_preimage, ha z hz]
  refine ⟨t,F,ht,⟨hfst,fun z hz => congrArg Prod.snd (ha z hz),hc.pos,hc.finite,
    fun _ hp => hc.ordered hp,?_,?_,?_,hZ,fun p hp _ hx => hr ⟨hx.1,sub p hp hx.2⟩⟩,sub⟩
  · intro p hp q hq hne
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hc.disjoint hp hq hne) hx hy
  · intro z hz
    obtain ⟨p,hp,hi⟩ := hc.covers z.1 ⟨z,hz,rfl⟩
    exact ⟨p,hp,(inside z hz p).mpr hi⟩
  · intro p hp
    obtain ⟨_,⟨z,hz,rfl⟩,hi⟩ := hc.hits p hp
    exact ⟨z,hz,(inside z hz p).mpr hi⟩

namespace Face

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ}

/-- Two disjoint finite families in the original parameter order, using one
shear for both. Each covers its own class by interiors, meets no zeros of
the other class and has zero-free chart boundaries. Either class may be empty. -/
theorem Crossing.cover (c : Crossing γ B) (hm : marked (γ '' Icc (-B) B) = ∅)
    {W : Set Boxes.Plane} (hW : IsOpen W)
    (hZ : zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v) ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let A := orderedZeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let N := Prod.swap '' orderedZeros γ (γ 0) (Icc c.u c.v) (Icc c.a c.b)
    let good := fun D : Set Boxes.Plane =>
      D ⊆ W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v) ∧
      ∀ z ∈ frontier D, c.σ (c.k z.2) - c.σ (c.k z.1) ≠ 0
    ∃ (g : ℝ → ℝ) (hg : Continuous g) (s t : ℝ) (F G : Set Boxes.Plane),
      let H := Shear.shear g hg
      s < ε ∧ t < ε ∧ BoxCover A Z H s F ∧ BoxCover N Z H t G ∧
      (∀ p ∈ F, ∀ q ∈ G, Disjoint (box H s p) (box H t q)) ∧
      (∀ p ∈ F, good (box H s p)) ∧ ∀ q ∈ G, good (box H t q) := by
  intro Z A N good
  obtain ⟨g,hg,graph,_⟩ := c.shear hm
  let H := Shear.shear g hg
  let U := W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)
  have hU : IsOpen U := hW.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hZU : Z ⊆ U := subset_inter hZ c.data.inside
  have part : Z = A ∪ N := c.data.partition
  have axis (z : Boxes.Plane) (hz : z ∈ Z) : H z = (z.1, 0) :=
    Prod.ext rfl (sub_eq_zero.mpr (graph z hz).symm)
  have first (z) : (H z).1 = z.1 := rfl
  obtain ⟨L,R,hL,hR,hAL,hNR,hd⟩ := normal_separation c.data.far_compact.isClosed
    c.data.near_compact.isClosed c.data.disjoint
  have hA : A ⊆ Z := part.symm ▸ subset_union_left
  have hN : N ⊆ Z := part.symm ▸ subset_union_right
  obtain ⟨s,F,hs,hF,sF⟩ := enclose_class c.data.compact c.data.far_compact
    (hL.inter hU) (subset_inter hAL (hA.trans hZU))
    (fun z hz => (part ▸ hz.1 : z ∈ A ∪ N).resolve_right
      (fun hn => disjoint_left.mp hd hz.2.1 (hNR hn)))
    first (fun z hz => axis z (hA hz)) hε
  obtain ⟨t,G,ht,hG,sG⟩ := enclose_class c.data.compact c.data.near_compact
    (hR.inter hU) (subset_inter hNR (hN.trans hZU))
    (fun z hz => (part ▸ hz.1 : z ∈ A ∪ N).resolve_left
      (fun ha => disjoint_left.mp hd (hAL ha) hz.2.1))
    first (fun z hz => axis z (hN hz)) hε
  have ok {K P : Set Boxes.Plane} {d : ℝ} (hc : BoxCover K Z H d P)
      {p} (hp : p ∈ P) (hu : box H d p ⊆ U) : good (box H d p) := by
    refine ⟨hu, fun z hz he => disjoint_left.mp (hc.avoids_frontier hp) ?_ hz⟩
    have hh := (hu ((box_closed H d p).frontier_subset hz)).2
    change z ∈ zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    rw [← c.data.chart_eq]
    exact ⟨⟨Ioo_subset_Icc_self hh.1,Ioo_subset_Icc_self hh.2⟩,he⟩
  exact ⟨g,hg,s,t,F,G,hs,ht,hF,hG,
    fun p hp q hq => hd.mono ((sF p hp).trans inter_subset_left)
      ((sG q hq).trans inter_subset_left),
    fun p hp => ok hF hp ((sF p hp).trans inter_subset_right),
    fun q hq => ok hG hq ((sG q hq).trans inter_subset_right)⟩

end Face
end Quadrisecants
