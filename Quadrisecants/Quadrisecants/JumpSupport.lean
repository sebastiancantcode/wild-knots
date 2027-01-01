import Quadrisecants.Prefix

namespace Quadrisecants.Face

open Set

/-- One closed gap, possibly a singleton, witnesses the change of value
in every sufficiently narrow strip containing it. -/
theorem jump_support {a b : ℝ} {S : Set ℝ} (hS : IsOpen S) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a < b) (F : ℝ → ℝ) (hne : F a ≠ F b)
    (hc : ∀ x ∈ S, ∀ y ∈ S, a ≤ x → x ≤ y → y ≤ b → Icc x y ⊆ S → F x = F y) :
    ∃ s t, a < s ∧ s ≤ t ∧ t < b ∧ (∀ z ∈ Icc s t, z ∉ S) ∧
      ∀ l r, l < s → t < r → ∃ x ∈ S, ∃ y ∈ S,
        a ≤ x ∧ l < x ∧ x < s ∧ t < y ∧ y < r ∧ y ≤ b ∧ F x ≠ F y := by
  let A := {x ∈ Icc a b | x ∈ S ∧ F x = F a}
  have hA : a ∈ A := ⟨left_mem_Icc.mpr hab.le, ha, rfl⟩
  have neA : A.Nonempty := ⟨a, hA⟩
  have bdA : BddAbove A := ⟨b, fun _ hx => hx.1.2⟩
  let s := sSup A
  have hs : s ∈ Icc a b := ⟨le_csSup bdA hA, csSup_le neA fun _ hx => hx.1.2⟩
  have hsS : s ∉ S := by
    intro h
    obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds h)
    obtain ⟨x, hx, hlx⟩ := exists_lt_of_lt_csSup neA hl
    have hxs : x ≤ s := le_csSup bdA hx
    have same {y : ℝ} (hsy : s ≤ y) (hyr : y < r) (hyb : y ≤ b) : y ∈ A := by
      have hy := sub ⟨hl.trans_le hsy, hyr⟩
      have hxy := hc x hx.2.1 y hy hx.1.1 (hxs.trans hsy) hyb fun _ ht =>
        sub ⟨hlx.trans_le ht.1, ht.2.trans_lt hyr⟩
      exact ⟨⟨hs.1.trans hsy, hyb⟩, hy, hxy.symm.trans hx.2.2⟩
    have hsb := hs.2.lt_of_ne fun e => hne (same hs.2 (e ▸ hr) le_rfl).2.2.symm
    obtain ⟨y, hsy, hy⟩ := exists_between (lt_min hr hsb)
    obtain ⟨hyr, hyb⟩ := lt_min_iff.mp hy
    exact hsy.not_ge (le_csSup bdA (same hsy.le hyr hyb.le))
  have has := hs.1.lt_of_ne fun e => hsS (e ▸ ha)
  have hsb := hs.2.lt_of_ne fun e => hsS (e.symm ▸ hb)
  let B := S ∩ Ioc s b
  have hB : b ∈ B := ⟨hb, hsb, le_rfl⟩
  have neB : B.Nonempty := ⟨b, hB⟩
  have bdB : BddBelow B := ⟨s, fun _ hy => hy.2.1.le⟩
  let t := sInf B
  have hst : s ≤ t := le_csInf neB fun _ hy => hy.2.1.le
  have htb : t ≤ b := csInf_le bdB hB
  have gap : ∀ z ∈ Icc s t, z ∉ S := by
    intro z hz h
    have hsz := hz.1.lt_of_ne fun e => hsS (e.symm ▸ h)
    obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds h)
    obtain ⟨y, hy, hyz⟩ := exists_between (max_lt hl hsz)
    obtain ⟨hly, hsy⟩ := max_lt_iff.mp hy
    have hyB : y ∈ B := ⟨sub ⟨hly, hyz.trans hr⟩, hsy, hyz.le.trans (hz.2.trans htb)⟩
    exact hyz.not_ge (hz.2.trans (csInf_le bdB hyB))
  have htS := gap t (right_mem_Icc.mpr hst)
  refine ⟨s, t, has, hst, htb.lt_of_ne fun e => htS (e.symm ▸ hb), gap, ?_⟩
  intro l r hl hr
  obtain ⟨x, hx, hlx⟩ := exists_lt_of_lt_csSup neA hl
  obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt neB hr
  have hxs : x < s := (show x ≤ s from le_csSup bdA hx).lt_of_ne fun e => hsS (e ▸ hx.2.1)
  have hty : t < y := (show t ≤ y from csInf_le bdB hy).lt_of_ne fun e => htS (e.symm ▸ hy.1)
  refine ⟨x, hx.2.1, y, hy.1, hx.1.1, hlx, hxs, hty, hyr, hy.2.2, ?_⟩
  intro he
  exact hy.2.1.not_ge (le_csSup bdA ⟨⟨(has.trans hy.2.1).le, hy.2.2⟩, hy.1,
    he.symm.trans hx.2.2⟩)

end Quadrisecants.Face
