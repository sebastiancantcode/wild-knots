import Quadrisecants.FirstExit
import Quadrisecants.Frame
import Quadrisecants.CompactPairs
import Quadrisecants.Anchors

/-!
# Cutting two paths at the first hits of a compact external path

The contact set is allowed to be disconnected. The cuts need only
retain one compact connected component of the time pairs.
-/

namespace Quadrisecants.Face

open Set Matching

variable {S : Type*} [TopologicalSpace S] [T2Space S] {k : ℝ → S} {T : Set ℝ}
  {C : Set (ℝ × ℝ)} {a b c d : ℝ} {o : S}

theorem cut_frame (hc : ContinuousOn k T) (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    (hcon : IsConnected C) (hk : IsCompact C) (hp : C ⊆ pairs k T)
    (hbc : b < c) (ha : Icc a b ⊆ T) (hb : Icc c d ⊆ T)
    (sl : Prod.fst '' C ⊆ Ioo a b) (sr : Prod.snd '' C ⊆ Ioo c d)
    (ho : o ∉ k '' Icc a b ∪ k '' Icc c d)
    (P : Path (k a) (k d)) (eb : k b ∈ range P) (ec : k c ∈ range P)
    (avoid : range P ⊆ ((k '' Icc a b ∩ k '' Icc c d) ∪ {o})ᶜ) :
    Nonempty (Frame k T C) := by
  obtain ⟨x,y,z,w,hxy,_,hzw,eL,eR,_⟩ := CompactPairs.projection_intervals htwo hcon hk hp
  have hleft := sl
  have hright := sr
  rw [eL] at hleft
  rw [eR] at hright
  have missed (q) (hq : q ∈ C) : k q.1 ∉ range P := by
    intro h
    apply avoid h
    exact .inl ⟨⟨_,Ioo_subset_Icc_self (sl (mem_image_of_mem _ hq)),rfl⟩,
      _,Ioo_subset_Icc_self (sr (mem_image_of_mem _ hq)),(hp hq).2.2.symm⟩
  have hK := (isCompact_range P.continuous).isClosed
  obtain ⟨a',b',aa,ax,yb,bb,ea',eb',h₁⟩ :=
    first_exit (hc.mono ha) hK P.source_mem_range eb (hleft (left_mem_Icc.mpr hxy)).1
      hxy (hleft (right_mem_Icc.mpr hxy)).2 (by
        intro t ht
        obtain ⟨q,hq,rfl⟩ := eL.symm.subset ht
        exact missed q hq)
  obtain ⟨c',d',cc,cz,wd,dd,ec',ed',h₂⟩ :=
    first_exit (hc.mono hb) hK ec P.target_mem_range (hright (left_mem_Icc.mpr hzw)).1
      hzw (hright (right_mem_Icc.mpr hzw)).2 (by
        intro t ht
        obtain ⟨q,hq,rfl⟩ := eR.symm.subset ht
        exact (hp hq).2.2 ▸ missed q hq)
  have s₁ := Icc_subset_Icc aa bb
  have s₂ := Icc_subset_Icc cc dd
  refine ⟨⟨a',b',c',d',(ax.trans_le hxy).trans yb,(bb.trans_lt hbc).trans_le cc,
    (cz.trans_le hzw).trans wd,s₁.trans ha,s₂.trans hb,?_,range P,
    ⟨_,_,P,rfl⟩,ea',eb',ec',ed',h₁,h₂,?_,o,?_⟩⟩
  · intro q hq
    have hl := eL.subset (mem_image_of_mem _ hq)
    have hr := eR.subset (mem_image_of_mem _ hq)
    exact ⟨⟨ax.trans_le hl.1,hl.2.trans_lt yb⟩,⟨cz.trans_le hr.1,hr.2.trans_lt wd⟩⟩
  · exact disjoint_left.mpr fun _ hx hy =>
      avoid hy (.inl ⟨image_mono s₁ hx.1,image_mono s₂ hx.2⟩)
  · rintro ((h|h)|h)
    · exact ho (.inl (image_mono s₁ h))
    · exact avoid h (.inr rfl)
    · exact ho (.inr (image_mono s₂ h))

end Quadrisecants.Face
