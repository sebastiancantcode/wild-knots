import Quadrisecants.FaceDomain
import Quadrisecants.NoAngle
import Quadrisecants.FacePaste

/-! A continuous choice of angle on a closed set prevents it from separating
the origin of a plane chart from its omitted point. -/

namespace Quadrisecants.Face

open Set

theorem same_face {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {K : Set S} (hk : IsClosed K) {v w : S} (hv : v ∉ K) (hw : w ∉ K) (hne : v ≠ w)
    (e : ({w}ᶜ : Set S) ≃ₜ ℂ) (he : e ⟨v, hne⟩ = 0) (f : S → ℝ) (hc : ContinuousOn f K)
    (ha : ∀ z ∈ K, ∀ hzw : z ≠ w,
      Complex.exp (f z * Complex.I) = NormedSpace.normalize (e ⟨z, hzw⟩)) :
    w ∈ connectedComponentIn Kᶜ v := by
  by_contra hsep
  obtain ⟨U, ho, hb, hu, hfr⟩ := face_domain hk hv hw hne e he hsep
  let L := e '' (Subtype.val ⁻¹' K)
  let j : ℂ → S := Subtype.val ∘ e.symm
  have hm : MapsTo j L K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [j, Function.comp_apply, e.symm_apply_apply, mem_preimage] using hx
  have hl : IsCompact L := by
    apply IsCompact.image _ e.continuous
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hk.isCompact
    intro x hx
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    exact ⟨⟨x, hxw⟩, rfl⟩
  have h0 : (0 : ℂ) ∉ L := by
    intro h
    have hj0 : j 0 = v := by simp [j, ← he]
    exact hv (hj0 ▸ hm h)
  have hf : ContinuousOn (f ∘ j) L :=
    hc.comp (continuous_subtype_val.comp e.symm.continuous).continuousOn hm
  have hang (z : ℂ) (hz : z ∈ L) :
      Complex.exp ((f ∘ j) z * Complex.I) = NormedSpace.normalize z := by
    have h := ha (j z) (hm hz) (e.symm z).property
    exact h.trans (congrArg NormedSpace.normalize (e.apply_symm_apply z))
  obtain ⟨g, hg, hn, R, hout⟩ := paste hl h0 ho hb hu hfr hf hang
  exact Separator.no_plane_angle hg hn (R := R) hout

end Quadrisecants.Face
