import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Endpoints of a component of the contact times

The path may run along the closed set for an interval. Both ends of each
maximal such interval, including a singleton, are approached from outside.
-/

namespace Quadrisecants.Face

open Set
open scoped Topology

theorem contact_ends {X : Type*} [TopologicalSpace X] {K : Set X} {β : ℝ → X}
    {a b : ℝ} (hK : IsClosed K) (hc : ContinuousOn β (Icc a b))
    (ha : β a ∉ K) (hb : β b ∉ K) (hi : InjOn β (Icc a b ∩ β ⁻¹' K))
    {z : X} (hz : z ∈ β '' Icc a b ∩ K) :
    ∃ u v : ℝ, a < u ∧ u ≤ v ∧ v < b ∧ z ∈ β '' Icc u v ∧
      β '' Icc u v ⊆ K ∧ InjOn β (Icc u v) ∧
      β u ∈ closure (β '' Icc a b \ K) ∧ β v ∈ closure (β '' Icc a b \ K) := by
  obtain ⟨⟨t, ht, rfl⟩, htk⟩ := hz
  let A := Icc a b ∩ β ⁻¹' K
  let C := connectedComponentIn A t
  have ca : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Icc hK
  have htA : t ∈ A := ⟨ht, htk⟩
  have htC : t ∈ C := mem_connectedComponentIn htA
  have sub : C ⊆ A := connectedComponentIn_subset _ _
  have conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr htA
  have cc : IsClosed C := isClosed_of_closure_subset
    (conn.isPreconnected.closure.subset_connectedComponentIn (subset_closure htC)
      (closure_minimal sub ca))
  have kc : IsCompact C := isCompact_Icc.of_isClosed_subset cc (sub.trans inter_subset_left)
  let u := sInf C
  let v := sSup C
  have eq : C = Icc u v := eq_Icc_of_connected_compact conn kc
  have ht' : t ∈ Icc u v := eq.subset htC
  have huv := ht'.1.trans ht'.2
  have inside {s : ℝ} (hs : s ∈ C) : s ∈ Ioo a b := by
    obtain ⟨hs', hsk⟩ := sub hs
    exact ⟨hs'.1.lt_of_ne fun e ↦ ha (e.symm ▸ hsk), hs'.2.lt_of_ne fun e ↦ hb (e ▸ hsk)⟩
  have endpoint (s : ℝ) (hs : s ∈ C) (hbound : s ∉ Ioo u v) :
      β s ∈ closure (β '' Icc a b \ K) := by
    have hcl : s ∈ closure Aᶜ := by
      rw [closure_compl]
      intro h
      obtain ⟨l, r, hmem, hn, hlr⟩ :=
        exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)
      have hsub : Icc l r ⊆ C := by
        unfold C
        rw [connectedComponentIn_eq hs]
        exact isPreconnected_Icc.subset_connectedComponentIn hmem hlr
      apply hbound
      rw [← interior_Icc, mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset hn (hsub.trans eq.subset)
    have hm : s ∈ closure (Ioo a b ∩ Aᶜ) := isOpen_Ioo.inter_closure ⟨inside hs, hcl⟩
    apply ((hc s (sub hs).1).mono (inter_subset_left.trans Ioo_subset_Icc_self)).mem_closure hm
    intro r hr
    have hr' := Ioo_subset_Icc_self hr.1
    exact ⟨⟨r,hr',rfl⟩, fun h ↦ hr.2 ⟨hr',h⟩⟩
  have hu := eq.symm.subset (left_mem_Icc.mpr huv)
  have hv := eq.symm.subset (right_mem_Icc.mpr huv)
  have hsub := eq.symm.subset.trans sub
  exact ⟨u,v,(inside hu).1,huv,(inside hv).2,⟨t,ht',rfl⟩,
    image_subset_iff.mpr (hsub.trans inter_subset_right), hi.mono hsub,
    endpoint u hu (fun h ↦ lt_irrefl _ h.1), endpoint v hv (fun h ↦ lt_irrefl _ h.2)⟩

end Quadrisecants.Face
