import Quadrisecants.CutHeightBase
import Quadrisecants.StripSigns

/-! Extend the coordinates on the two closed chart balls at once,
keeping opposite strict signs on two disjoint closed sets. -/

namespace Quadrisecants.EndCollar.CutHeight
open Set Metric
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K U A D : Set Y} {x : Y}

theorem glue (B C : CutBall K)
    (subB : B.solid ⊆ U) (subC : C.solid ⊆ U) (sep : Disjoint B.solid C.solid)
    (ca : IsClosed A) (cd : IsClosed D) (ad : Disjoint A D)
    (outside : Uᶜ ⊆ A) (pos : x ∈ D) (cover : K ⊆ (A ∪ D) ∪ (B.solid ∪ C.solid))
    (ba : ∀ y ∈ A ∩ B.solid, B.height y < 0) (bd : ∀ y ∈ D ∩ B.solid, 0 < B.height y)
    (ea : ∀ y ∈ A ∩ C.solid, C.height y < 0) (ed : ∀ y ∈ D ∩ C.solid, 0 < C.height y) :
    ∃ P : CutHeight K x U, P.left = B ∧ P.right = C := by
  classical
  let g := B.solid.piecewise B.height C.height
  have gb : EqOn g B.height B.solid := fun y hy => ite_eq_left hy
  have gc : EqOn g C.height C.solid :=
    fun y hy => ite_eq_right (fun h => disjoint_left.mp sep h hy)
  have cont := (B.height_cont.congr gb).union_of_isClosed (C.height_cont.congr gc)
    B.compact.isClosed C.compact.isClosed
  have neg : ∀ y ∈ A ∩ (B.solid ∪ C.solid), g y < 0 := by
    rintro y ⟨hy,h|h⟩
    · exact (gb h).trans_lt (ba y ⟨hy,h⟩)
    exact (gc h).trans_lt (ea y ⟨hy,h⟩)
  have plus : ∀ y ∈ D ∩ (B.solid ∪ C.solid), 0 < g y := by
    rintro y ⟨hy,h|h⟩
    · exact (bd y ⟨hy,h⟩).trans_eq (gb h).symm
    exact (ed y ⟨hy,h⟩).trans_eq (gc h).symm
  obtain ⟨H,hH,lo,up,eq⟩ := StripSigns.extend ca cd ad (B.compact.union C.compact) cont neg plus
  have hb : EqOn H B.height B.solid := fun y hy =>
    (eq y (.inl hy)).trans ((sub_zero _).trans (gb hy))
  have hc : EqOn H C.height C.solid := fun y hy =>
    (eq y (.inr hy)).trans ((sub_zero _).trans (gc hy))
  have center (Z : CutBall K) (hz : EqOn H Z.height Z.solid) :
      Z.center ∈ K ∩ H ⁻¹' {0} :=
    ⟨(Z.straight 0 (mem_closedBall_self Z.pos.le)).self_of_nhds.mpr rfl,
      (hz (Z.hole_subset Z.center_mem)).trans Z.height_center⟩
  refine ⟨⟨⟨H,hH⟩,B,C,subB,subC,sep,up _ pos,fun z hz => lo z (outside hz),?_,?_,?_⟩,rfl,rfl⟩
  · ext y
    constructor
    · rintro ⟨hk,h⟩
      change H y = 0 at h
      rcases cover hk with (hy | hy) | (hy | hy)
      · exact ((lo y hy).ne h).elim
      · exact ((up y hy).ne' h).elim
      · exact Or.inl ((B.height_zero hy hk).mp ((hb hy).symm.trans h))
      exact Or.inr ((C.height_zero hy hk).mp ((hc hy).symm.trans h))
    · rintro (hy | hy)
      · exact (show y = B.center from hy).symm ▸ center B hb
      exact (show y = C.center from hy).symm ▸ center C hc
  · exact fun q hq => (hb (mem_image_of_mem _ hq)).trans (B.height_eq hq)
  · exact fun q hq => (hc (mem_image_of_mem _ hq)).trans (C.height_eq hq)

end
end Quadrisecants.EndCollar.CutHeight
