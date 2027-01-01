import Quadrisecants.BoxLift

namespace Quadrisecants.Face

open Set

/-- A change of value between the two ends occurs across an admissible
interval. Its left endpoint may be moved toward the last occurrence of
the initial value, even if different components share that value. -/
theorem jump_interval {a b : ℝ} {S : Set ℝ} (hS : IsOpen S) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a < b) (F : ℝ → ℝ) (hne : F a ≠ F b)
    (hc : ∀ x ∈ S, ∀ y ∈ S, a ≤ x → x ≤ y → y ≤ b → Icc x y ⊆ S → F x = F y)
    (D : ℝ → ℝ → Prop)
    (hm : ∀ l r, D l r → ∀ x ∈ Icc l r, D x r)
    (hd : ∀ z ∈ Icc a b, z ∉ S → ∃ l ∈ S, ∃ r ∈ S,
      a ≤ l ∧ l < z ∧ z < r ∧ r ≤ b ∧ D l r) :
    ∃ l ∈ S, ∃ r ∈ S, a ≤ l ∧ l < r ∧ r ≤ b ∧ D l r ∧ F l ≠ F r := by
  let A := {x ∈ Icc a b | x ∈ S ∧ F x = F a}
  have hA : a ∈ A := ⟨left_mem_Icc.mpr hab.le, ha, rfl⟩
  have nonempty : A.Nonempty := ⟨a, hA⟩
  have bound : BddAbove A := ⟨b, fun _ hx => hx.1.2⟩
  let z := sSup A
  have hz : z ∈ Icc a b := ⟨le_csSup bound hA, csSup_le nonempty fun _ hx => hx.1.2⟩
  have hzS : z ∉ S := by
    intro hs
    obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hs)
    obtain ⟨x, hx, hlx⟩ := exists_lt_of_lt_csSup nonempty hl
    have hxz : x ≤ z := le_csSup bound hx
    have interval {y : ℝ} (hy : y < r) : Icc x y ⊆ S :=
      fun _ ht => sub ⟨hlx.trans_le ht.1, ht.2.trans_lt hy⟩
    have hzb : z < b := hz.2.lt_of_ne fun e =>
      hne (hx.2.2.symm.trans (hc x hx.2.1 b hb hx.1.1 hx.1.2 le_rfl
        (interval (e ▸ hr))))
    obtain ⟨y, hzy, hy⟩ := exists_between (lt_min hr hzb)
    obtain ⟨hyr, hyb⟩ := lt_min_iff.mp hy
    have hyS := sub ⟨hl.trans hzy, hyr⟩
    have hxy := hc x hx.2.1 y hyS hx.1.1 (hxz.trans hzy.le) hyb.le (interval hyr)
    exact hzy.not_ge (le_csSup bound ⟨⟨hz.1.trans hzy.le, hyb.le⟩, hyS,
      hxy.symm.trans hx.2.2⟩)
  obtain ⟨l, _, r, hr, _, hlz, hzr, hrb, hD⟩ := hd z hz hzS
  obtain ⟨x, hx, hlx⟩ := exists_lt_of_lt_csSup nonempty hlz
  have hxr := (le_csSup bound hx).trans_lt hzr
  refine ⟨x, hx.2.1, r, hr, hx.1.1, hxr, hrb, hm l r hD x ⟨hlx.le, hxr.le⟩, ?_⟩
  intro he
  exact hzr.not_ge (le_csSup bound ⟨⟨hz.1.trans hzr.le, hrb⟩, hr, he.symm.trans hx.2.2⟩)

end Quadrisecants.Face
