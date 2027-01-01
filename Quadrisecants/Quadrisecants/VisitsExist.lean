import Quadrisecants.Visits
import Quadrisecants.CompactPairs
import Quadrisecants.CrossGaps

/-!
# Choosing visits around a compact component

Trim both parameter intervals at points missing the opposite image.
The component stays covered, and every shared image value comes from the
interior of each interval.
-/

namespace Quadrisecants.Separator

open Set Metric Matching

private theorem inner_image {X : Type*} {k : ℝ → X} {l r : ℝ} {Y : Set X}
    (hl : k l ∉ Y) (hr : k r ∉ Y) {z : X} (hz : z ∈ k '' Icc l r) (hy : z ∈ Y) :
    z ∈ k '' interior (Icc l r) := by
  obtain ⟨t, ht, rfl⟩ := hz
  rw [interior_Icc]
  exact ⟨t, ⟨ht.1.lt_of_ne fun e ↦ hl (e.symm ▸ hy),
    ht.2.lt_of_ne fun e ↦ hr (e ▸ hy)⟩, rfl⟩

def IntervalVisits {E : Type*} [NormedAddCommGroup E] (k : ℝ → sphere (0:E) 1)
    (T : Set ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ v : Visits k T C, ∃ a b c d : ℝ, a < b ∧ c < d ∧ v.A = Icc a b ∧ v.B = Icc c d

theorem visits_exist {E : Type*} [NormedAddCommGroup E] {k : ℝ → sphere (0 : E) 1}
    {T : Set ℝ} {p : ℝ × ℝ} {C : Set (ℝ × ℝ)}
    (ho : IsOpen T) (hc : ContinuousOn k T) (htwo : ∀ v, {t ∈ T | k t = v}.encard ≤ 2)
    (hp : p ∈ pairs k T) (he : C = connectedComponentIn (pairs k T) p) (hk : IsCompact C) :
    IntervalVisits k T C := by
  obtain ⟨w, _⟩ := CompactPairs.locate ho hc htwo hp he hk
  obtain ⟨⟨a, ha, b, hb, hab, hA, na, nb⟩, ⟨c, hc', d, hd, hcd, hB, nc, nd⟩⟩ :=
    w.cross_gaps hc htwo hp he
  have sa : Icc a b ⊆ Icc w.a w.b := Icc_subset_Icc ha.1.le hb.2.le
  have sb : Icc c d ⊆ Icc w.c w.d := Icc_subset_Icc hc'.1.le hd.2.le
  refine ⟨⟨Icc a b, Icc c d, isCompact_Icc, isCompact_Icc, isPreconnected_Icc,
    sa.trans w.left, sb.trans w.right, ?_, ?_, ?_⟩,a,b,c,d,hab,hcd,rfl,rfl⟩
  · intro s hs t ht
    exact ((sa hs).2.trans_lt w.bc).trans_le (sb ht).1
  · intro q hq
    exact ⟨Ioo_subset_Icc_self (hA (mem_image_of_mem _ hq)),
      Ioo_subset_Icc_self (hB (mem_image_of_mem _ hq))⟩
  · intro z hz
    exact ⟨inner_image na nb hz.1 (image_mono sb hz.2),
      inner_image nc nd hz.2 (image_mono sa hz.1)⟩

end Quadrisecants.Separator
