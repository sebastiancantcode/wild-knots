import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-! A face separated from the pole is bounded in the punctured-plane chart. -/

namespace Quadrisecants.Face

open Set

private theorem closure_component {S : Type*} [TopologicalSpace S] {F : Set S}
    {v : S} (hv : v ∈ F) :
    closure (connectedComponentIn F v) ∩ F ⊆ connectedComponentIn F v := by
  have hs : connectedComponentIn F v ⊆ closure (connectedComponentIn F v) ∩ F :=
    subset_inter subset_closure (connectedComponentIn_subset _ _)
  have hp := isPreconnected_connectedComponentIn.subset_closure hs inter_subset_left
  exact hp.subset_connectedComponentIn (hs (mem_connectedComponentIn hv)) inter_subset_right

/-- Local connectedness is needed only in the plane. The closure of the component
in the original space misses the pole and gives a compact bound in the chart. -/
theorem face_domain {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {K : Set S} (hk : IsClosed K) {v w : S} (hv : v ∉ K) (hw : w ∉ K) (hne : v ≠ w)
    (e : ({w}ᶜ : Set S) ≃ₜ ℂ) (he : e ⟨v, hne⟩ = 0)
    (hsep : w ∉ connectedComponentIn Kᶜ v) :
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ 0 ∈ U ∧
      frontier U ⊆ e '' (Subtype.val ⁻¹' K) := by
  let j : ℂ → S := Subtype.val ∘ e.symm
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hj0 : j 0 = v := by simp [j, ← he]
  let V := j ⁻¹' Kᶜ
  have ho : IsOpen V := hk.isOpen_compl.preimage hj.continuous
  have h0 : (0 : ℂ) ∈ V := by
    change j 0 ∉ K
    rwa [hj0]
  let U := connectedComponentIn V 0
  have hu : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z (connectedComponentIn_subset V 0 hz)
    refine ⟨r, hr, ?_⟩
    unfold U
    rw [connectedComponentIn_eq hz]
    exact (convex_ball z r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball
  have hz : (0 : ℂ) ∈ U := mem_connectedComponentIn h0
  refine ⟨U, hu, ?_, hz, ?_⟩
  · let C := connectedComponentIn Kᶜ v
    have hmiss : w ∉ closure C := fun h => hsep (closure_component hv ⟨h, hw⟩)
    have hr : closure C ⊆ range j := by
      intro x hx
      have hxw : x ≠ w := fun h => hmiss (h ▸ hx)
      exact ⟨e ⟨x, hxw⟩, by simp [j]⟩
    have hb := hj.isInducing.isCompact_preimage' isClosed_closure.isCompact hr
    apply hb.isBounded.subset
    have hm : j '' U ⊆ C := by
      have hp : IsPreconnected U := isPreconnected_connectedComponentIn
      apply (hp.image j hj.continuous.continuousOn).subset_connectedComponentIn ⟨0, hz, hj0⟩
      rintro _ ⟨z, hzu, rfl⟩
      exact connectedComponentIn_subset V 0 hzu
    exact fun z hzu => subset_closure (hm ⟨z, hzu, rfl⟩)
  · rw [hu.frontier_eq]
    rintro z ⟨hzcl, hzout⟩
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    change j z ∈ K
    by_contra h
    exact hzout (closure_component h0 ⟨hzcl, h⟩)

end Quadrisecants.Face
