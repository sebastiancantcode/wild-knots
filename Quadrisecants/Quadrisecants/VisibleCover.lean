import Quadrisecants.Visible
import Quadrisecants.CapContract
import Mathlib.Tactic.Linarith

namespace Quadrisecants.Columns

open Set

/-- In a closed cylinder a graph missing both caps has a complement covered
by two relatively open contractible sets. Their overlap consists precisely
of the full columns over points outside the projection of the graph. -/
theorem visible_cover {T : Type*} [TopologicalSpace T] [T2Space T]
    [ContractibleSpace T] [CompactSpace T] {η : ℝ} {Z : Set (T × ℝ)}
    (he : 0 < η) (hg : HeightGraph Z) (hn : ∀ i z, (i,z) ∈ Z → |z| < η) :
    let D := (Set.univ : Set T) ×ˢ Icc (-η) η
    let A := upward Z
    let B := downward Z
    IsOpen A ∧ IsOpen B ∧ (A ∩ D) ∪ (B ∩ D) = D \ Z ∧
      ContractibleSpace ↥(A ∩ D) ∧ ContractibleSpace ↥(B ∩ D) ∧
      (A ∩ D) ∩ (B ∩ D) = (Prod.fst '' Z)ᶜ ×ˢ Icc (-η) η := by
  intro D A B
  have slide {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1-u)*a + u*b ∈ Icc a b := by
    constructor
    · linarith only [mul_nonneg hu.1 (sub_nonneg.mpr hab)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hab)]
  have ends := neg_le_self he.le
  refine ⟨isOpen_upward hg.compact,isOpen_downward hg.compact,?_,?_,?_,?_⟩
  · rw [← union_inter_distrib_right,show A ∪ B = Zᶜ from upward_union_downward hg,
      inter_comm]
    rfl
  · apply contract_cap _ η
    · intro i
      exact ⟨fun z h hz => (abs_lt.mp (hn i z hz)).2.not_ge h,
        mem_univ i,ends,le_rfl⟩
    · rintro i z ⟨hv,_,hl,hr⟩ u hu
      have h := slide hr hu
      exact ⟨fun w hw => hv w (h.1.trans hw),mem_univ i,hl.trans h.1,h.2⟩
  · apply contract_cap _ (-η)
    · intro i
      exact ⟨fun z h hz => (abs_lt.mp (hn i z hz)).1.not_ge h,
        mem_univ i,le_rfl,ends⟩
    · rintro i z ⟨hv,_,hl,hr⟩ u hu
      have h := slide hl (show 1 - u ∈ Icc (0 : ℝ) 1 from
        ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩)
      rw [sub_sub_cancel,add_comm] at h
      exact ⟨fun w hw => hv w (hw.trans h.2),mem_univ i,h.1,h.2.trans hr⟩
  · rw [inter_inter_inter_comm,inter_self,
      show A ∩ B = _ from upward_inter_downward Z]
    ext ⟨i,z⟩
    simp only [D,mem_inter_iff,mem_preimage,mem_prod,mem_univ,true_and]

end Quadrisecants.Columns
