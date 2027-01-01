import Quadrisecants.OrientedArc
import Quadrisecants.SecantBox

/-!
# Boxes at every point of a compact interior subarc

Both endpoints of the smaller deleted arc are included. All radii
are measured in the original Euclidean metric after translation.
-/

namespace Quadrisecants.Family
open Set Metric Local Wild Face
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : Set E} {δ : ℝ}

structure LocalBox (L : Set E) (δ : ℝ) where
  A : ParamArc L
  unmarked : marked L = ∅
  wild : ∀ t ∈ Ioo A.a A.b, ¬FlatAt L (A.k t)
  R : ℝ
  pos : 0 < R
  lt : R < δ
  right : A.p < A.b
  last : A.k A.b ∉ closedBall (0 : E) R
  first : A.p = A.a ∨ (A.a < A.p ∧ A.k A.a ∉ closedBall (0 : E) R)
  D : SecantBox A (ball 0 R)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem ParamArc.local_box (V : ParamArc K)
    (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    (hm : marked K = ∅) (hw : ∀ t ∈ Ioo V.a V.b, ¬FlatAt K (V.k t))
    {c d : ℝ} (hc : V.a < c) (hd' : d < V.b) (lt : c < d) (hp : V.p ∈ Icc c d)
    (hδ : 0 < δ) : Nonempty (LocalBox (V.k '' Icc c d) δ) := by
  have hs : Icc c d ⊆ Icc V.a V.b := Icc_subset_Icc hc.le hd'.le
  let T : ParamArc (V.k '' Icc c d) :=
    ⟨c,d,V.p,hp,V.k,V.cont.mono hs,V.inj.mono hs,rfl,V.center⟩
  obtain ⟨A,hab,wild⟩ := T.orient lt (V.sub_wild hw hc.le hd'.le)
  obtain ⟨R,hR,hsmall,hr,hl⟩ := A.avoid_ends hab hδ
  have sub : V.k '' Icc c d ⊆ K := (image_mono hs).trans V.image.subset
  have hem : marked (V.k '' Icc c d) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Q hQ
    have e := marked_mono sub hQ
    rw [hm] at e
    exact e
  obtain ⟨D⟩ := A.box V h hd ⟨hc.trans_le hp.1,hp.2.trans_lt hd'⟩ hm hw
    isOpen_ball (mem_ball_self hR) (inter_subset_right.trans sub)
  exact ⟨⟨A,hem,wild,R,hR,hsmall,hab,hr,hl,D⟩⟩

/-- Work in coordinates centered at an arbitrary point of the smaller arc. -/
theorem local_boxes (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {f : ℝ → E} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hm : marked (f '' Icc a b) = ∅) (hw : ∀ t ∈ Ioo a b, ¬FlatAt (f '' Icc a b) (f t))
    (hc : a < c) (hd' : d < b) (lt : c < d)
    {p : E} (hp : p ∈ f '' Icc c d) (hδ : 0 < δ) :
    Nonempty (LocalBox ((fun x => x - p) '' (f '' Icc c d)) δ) := by
  obtain ⟨t,ht,rfl⟩ := hp
  have h₀ := Icc_subset_Icc hc.le hd'.le ht
  let V := ParamArc.centered h₀ hf hi
  rw [image_image]
  exact V.local_box h hd (marked_sub hm (f t)) (ParamArc.wild_centered h₀ hf hi hw)
    hc hd' lt ht hδ

end
end Quadrisecants.Family
