import Quadrisecants.VisitsExist

/-!
# Two parameter intervals missing one common pole

The image of an endpoint of the first enlarged interval lies off the
component. Remove its entire fiber before choosing the final intervals.
This keeps the component unchanged and works in any Hausdorff target.
-/

namespace Quadrisecants.Separator

open Set Matching

theorem pole_windows_of_pairs {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {k : ℝ → Y} {T : Set ℝ} {p : ℝ × ℝ} {C : Set (ℝ × ℝ)}
    (ho : IsOpen T) (hc : ContinuousOn k T) (htwo : ∀ v, {t ∈ T | k t = v}.encard ≤ 2)
    (hp : p ∈ pairs k T) (he : C = connectedComponentIn (pairs k T) p) (hk : IsCompact C) :
    ∃ a b c d : ℝ, ∃ o : Y, a < b ∧ b < c ∧ c < d ∧
      Icc a b ⊆ T ∧ Icc c d ⊆ T ∧ Prod.fst '' C ⊆ Ioo a b ∧ Prod.snd '' C ⊆ Ioo c d ∧
      Disjoint (k '' Icc a b ∩ k '' Icc c d) {k a, k b, k c, k d} ∧
      o ∉ k '' Icc a b ∪ k '' Icc c d := by
  obtain ⟨w, _, _, hmiss, _⟩ := CompactPairs.locate ho hc htwo hp he hk
  let o := k w.a
  let S := T ∩ k ⁻¹' ({o}ᶜ : Set Y)
  have os : IsOpen S := hc.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have st : S ⊆ T := inter_subset_left
  have two (v : Y) : {t ∈ S | k t = v}.encard ≤ 2 :=
    (encard_mono (show {t ∈ S | k t = v} ⊆ {t ∈ T | k t = v} from
      fun _ h ↦ ⟨st h.1,h.2⟩)).trans (htwo v)
  have pc : p ∈ C := he ▸ mem_connectedComponentIn hp
  have con : IsPreconnected C := he ▸ isPreconnected_connectedComponentIn
  have ct : C ⊆ pairs k T := he ▸ connectedComponentIn_subset _ _
  have cs : C ⊆ pairs k S := by
    intro q hq
    have h := ct hq
    have ne : k q.1 ≠ o := fun e ↦
      disjoint_left.mp hmiss ⟨q, hq, e⟩ (mem_insert _ _)
    exact ⟨⟨⟨h.1.1, ne⟩, ⟨h.1.2, h.2.2.symm.trans_ne ne⟩⟩, h.2⟩
  have eq : C = connectedComponentIn (pairs k S) p := by
    have sub : pairs k S ⊆ pairs k T := fun _ h ↦ ⟨⟨st h.1.1, st h.1.2⟩, h.2⟩
    exact Subset.antisymm (con.subset_connectedComponentIn pc cs)
      ((connectedComponentIn_mono p sub).trans he.symm.subset)
  obtain ⟨v⟩ := CompactPairs.windows os two ⟨⟨p,pc⟩,con⟩ hk cs
  obtain ⟨⟨a, ha, b, hb, hab, hA, na, nb⟩, ⟨c, hc', d, hd, hcd, hB, nc, nd⟩⟩ :=
    v.cross_gaps (hc.mono st) two (cs pc) eq
  have sa : Icc a b ⊆ Icc v.a v.b := Icc_subset_Icc ha.1.le hb.2.le
  have sb : Icc c d ⊆ Icc v.c v.d := Icc_subset_Icc hc'.1.le hd.2.le
  have asub := sa.trans v.left
  have bsub := sb.trans v.right
  refine ⟨a,b,c,d,o,hab,(hb.2.trans v.bc).trans hc'.1,hcd,
    asub.trans st,bsub.trans st,hA,hB,disjoint_left.mpr ?_,?_⟩
  · rintro z ⟨hz, hz'⟩ (rfl | rfl | rfl | rfl)
    · exact na (image_mono sb hz')
    · exact nb (image_mono sb hz')
    · exact nc (image_mono sa hz)
    · exact nd (image_mono sa hz)
  · rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · exact (asub ht).2 e
    · exact (bsub ht).2 e

end Quadrisecants.Separator
