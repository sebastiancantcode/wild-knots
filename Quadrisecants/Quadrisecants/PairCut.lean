import Quadrisecants.DiskCut
import Quadrisecants.SlitAngle
import Quadrisecants.Trimmed

/-! Two disjoint paths approaching the tip determine an ordered pair of
entrances and an intervening arc in the slit disk. -/

namespace Quadrisecants.Slit

open Set

structure Approach (ρ : ℝ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  stop : γ 1 = 0
  start : ρ < ‖γ 0‖
  off : ∀ t ∈ Ico (0:ℝ) 1, ‖γ t‖ ≤ ρ → γ t ∉ ray

structure Pair (ρ : ℝ) (γ η : ℝ → ℂ) where
  r : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  hr : r ∈ Ico 0 1
  hs : s ∈ Ico 0 1
  ha : 0 < a
  hb : b < 1
  first : γ r = polar ρ (0,a)
  last : η s = polar ρ (0,b)
  left : ∀ t ∈ Ico r 1, ‖γ t‖ ≤ ρ ∧ γ t ∉ ray
  right : ∀ t ∈ Ico s 1, ‖η t‖ ≤ ρ ∧ η t ∉ ray
  arc : Cut ρ a b (γ '' Icc r 1) (η '' Icc s 1)

theorem pair {γ η : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (hg : Approach ρ γ) (he : Approach ρ η)
    (hd : Disjoint (γ '' Ico 0 1) (η '' Ico 0 1)) :
    Nonempty (Pair ρ γ η) ∨ Nonempty (Pair ρ η γ) := by
  obtain ⟨r,hr,a,ha,hra,fg,sg,lg⟩ := trimmed hg.cont hg.stop hp hg.start hg.off
  obtain ⟨s,hs,b,hb,hsb,fe,se,le⟩ := trimmed he.cont he.stop hp he.start he.off
  have hne : a ≠ b := by
    intro h
    exact disjoint_left.mp hd ⟨r,hr,hra.symm⟩ ⟨s,hs,by rw [h,hsb]⟩
  have hA : IsClosed (γ '' Icc r 1) :=
    (isCompact_Icc.image_of_continuousOn (hg.cont.mono (Icc_subset_Icc_left hr.1))).isClosed
  have hB : IsClosed (η '' Icc s 1) :=
    (isCompact_Icc.image_of_continuousOn (he.cont.mono (Icc_subset_Icc_left hs.1))).isClosed
  have hAB : (γ '' Icc r 1) ∩ (η '' Icc s 1) ⊆ {0} := by
    rintro z ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    rcases hu.2.eq_or_lt with rfl | hu'
    · exact eu.symm.trans hg.stop
    rcases hv.2.eq_or_lt with rfl | hv'
    · exact ev.symm.trans he.stop
    exact (disjoint_left.mp hd ⟨u,⟨hr.1.trans hu.1,hu'⟩,eu⟩
      ⟨v,⟨hs.1.trans hv.1,hv'⟩,ev⟩).elim
  have side (x : ℝ) (hx : 0 ≤ x) :
      polar ρ (x,0) ∉ (γ '' Icc r 1) ∪ (η '' Icc s 1) ∧
      polar ρ (x,1) ∉ (γ '' Icc r 1) ∪ (η '' Icc s 1) :=
    ⟨fun h => h.elim (sg x hx).1 (se x hx).1, fun h => h.elim (sg x hx).2 (se x hx).2⟩
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨arc⟩ := cut hp ha.1 hab hb.2 hA hB hAB side (fun t ht => ⟨fg t ht, fe t ht⟩)
    exact Or.inl ⟨⟨r,s,a,b,hr,hs,ha.1,hb.2,hra.symm,hsb.symm,lg,le,arc⟩⟩
  · rw [inter_comm] at hAB
    simp only [union_comm (γ '' Icc r 1)] at side
    obtain ⟨arc⟩ := cut hp hb.1 hba ha.2 hB hA hAB side (fun t ht => ⟨fe t ht, fg t ht⟩)
    exact Or.inr ⟨⟨s,r,b,a,hs,hr,hb.1,ha.2,hsb.symm,hra.symm,le,lg,arc⟩⟩

end Quadrisecants.Slit
