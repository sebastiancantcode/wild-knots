import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

namespace Quadrisecants.Reclock

open Set

variable {c : unitInterval → unitInterval}

theorem surjective_of_clock (hc : Continuous c) (hm : Monotone c)
    (h0 : c 0 = 0) (h1 : c 1 = 1) : Function.Surjective c := by
  have hi := hc.continuousOn.image_Icc_of_monotoneOn
    (show (0 : unitInterval) ≤ 1 from zero_le_one) (hm.monotoneOn _)
  rw [h0, h1] at hi
  intro y
  obtain ⟨x, _, hx⟩ := hi.symm.subset (show y ∈ Icc (0 : unitInterval) 1 from y.property)
  exact ⟨x, hx⟩

/-- Once the clock identifies precisely the constant intervals of the
original path, its factor varies on every nonempty open set. -/
theorem no_open_collapse {S : Type*} {f g : unitInterval → S}
    (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) (h1 : c 1 = 1)
    (hf : ∀ s t, s ≤ t → (c s = c t ↔ ∀ u ∈ Icc s t, f u = f s))
    (hg : ∀ t, g (c t) = f t) (O : Set unitInterval) (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ a ∈ O, ∃ b ∈ O, g a ≠ g b := by
  obtain ⟨l, r, hlr, hsub⟩ := ho.exists_Ioo_subset hne
  obtain ⟨a, hla, har⟩ := exists_between hlr
  obtain ⟨b, hab, hbr⟩ := exists_between har
  have surj := surjective_of_clock hc hm h0 h1
  obtain ⟨s, rfl⟩ := surj a
  obtain ⟨t, rfl⟩ := surj b
  have hst : s < t := lt_of_not_ge fun h => hab.not_ge (hm h)
  by_contra h
  apply hab.ne
  apply (hf s t hst.le).mpr
  intro u hu
  have hu' : c u ∈ O := hsub ⟨hla.trans_le (hm hu.1), (hm hu.2).trans_lt hbr⟩
  rw [← hg u, ← hg s]
  exact not_ne_iff.mp (fun ne => h ⟨c u, hu', c s, hsub ⟨hla, har⟩, ne⟩)

end Quadrisecants.Reclock
