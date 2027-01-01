import Quadrisecants.CenteredArc
import Quadrisecants.ConeContact

/-! Reversing the parameter makes every central endpoint a left endpoint.
The target ball can then avoid every other endpoint simultaneously. -/

namespace Quadrisecants.Family.ParamArc
open Set Metric Wild
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {L : Set E} (A : ParamArc L)

private theorem neg_maps {a b : ℝ} :
    MapsTo (fun t => -t) (Icc (-b) (-a)) (Icc a b) :=
  by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]

def reverse : ParamArc L where
  a := -A.b
  b := -A.a
  p := -A.p
  base := ⟨neg_le_neg A.base.2, neg_le_neg A.base.1⟩
  k := A.k ∘ (fun t => -t)
  cont := A.cont.comp continuous_neg.continuousOn neg_maps
  inj := A.inj.comp (fun _ _ _ _ e => neg_injective e) neg_maps
  image := by
    rw [image_comp]
    refine Eq.trans ?_ A.image
    congr 1
    apply Subset.antisymm neg_maps.image_subset
    intro x hx
    exact ⟨-x,⟨neg_le_neg hx.2,neg_le_neg hx.1⟩,neg_neg _⟩
  center := by simp [A.center]

theorem avoid_ends (right : A.p < A.b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ R < δ ∧ A.k A.b ∉ closedBall (0 : E) R ∧
      (A.p = A.a ∨ (A.a < A.p ∧ A.k A.a ∉ closedBall (0 : E) R)) := by
  have sep (x) (hx : x ∈ Icc A.a A.b) (hne : x ≠ A.p) : 0 < dist (A.k x) 0 :=
    dist_pos.mpr (fun he => hne (A.inj hx A.base (he.trans A.center.symm)))
  have hab := A.base.1.trans A.base.2
  have hr := lt_min hδ (sep _ (right_mem_Icc.mpr hab) right.ne')
  rcases A.base.1.eq_or_lt with eq | lt
  · obtain ⟨R,hR,h⟩ := exists_between hr
    exact ⟨R,hR,(lt_min_iff.mp h).1,
      fun hx => (lt_min_iff.mp h).2.not_ge (mem_closedBall.mp hx),.inl eq.symm⟩
  obtain ⟨R,hR,h⟩ := exists_between (lt_min hr (sep _ (left_mem_Icc.mpr hab) lt.ne))
  rw [lt_min_iff,lt_min_iff] at h
  exact ⟨R,hR,h.1.1, fun hx => h.1.2.not_ge (mem_closedBall.mp hx),
    .inr ⟨lt,fun hx => h.2.not_ge (mem_closedBall.mp hx)⟩⟩

variable [NormedSpace ℝ E]

theorem orient (hab : A.a < A.b) (hw : ∀ t ∈ Ioo A.a A.b, ¬ FlatAt L (A.k t)) :
    ∃ V : ParamArc L, V.p < V.b ∧ ∀ t ∈ Ioo V.a V.b, ¬FlatAt L (V.k t) := by
  rcases A.base.2.eq_or_lt with he | hl
  · refine ⟨A.reverse,neg_lt_neg (he.symm ▸ hab : A.a < A.p),?_⟩
    intro t ht
    apply hw (-t)
    change t ∈ Ioo (-A.b) (-A.a) at ht
    constructor <;> linarith [ht.1,ht.2]
  exact ⟨A,hl,hw⟩

theorem sub_wild (hw : ∀ t ∈ Ioo A.a A.b, ¬FlatAt L (A.k t))
    {c d : ℝ} (hc : A.a ≤ c) (hd : d ≤ A.b) :
    ∀ t ∈ Ioo c d, ¬FlatAt (A.k '' Icc c d) (A.k t) := by
  intro t ht hf
  exact hw t ⟨hc.trans_lt ht.1,ht.2.trans_le hd⟩
    ((flatAt_congr (A.subarc_germ (Icc_subset_Icc hc hd) ht)).mp hf)

end
end Quadrisecants.Family.ParamArc
