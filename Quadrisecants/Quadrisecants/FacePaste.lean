import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Piecewise
import Mathlib.Topology.TietzeExtension

/-!
# Pasting a phase across a bounded face

An argument on a compact set containing the frontier supplies a circle-valued
extension on the face. Off the face the map keeps the original radial direction.
-/

namespace Quadrisecants.Face

open Set

theorem paste {K U : Set ℂ} {f : ℂ → ℝ} (hk : IsCompact K) (h0 : (0 : ℂ) ∉ K)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hu : (0 : ℂ) ∈ U)
    (hfr : frontier U ⊆ K) (hc : ContinuousOn f K)
    (he : ∀ z ∈ K, Complex.exp (f z * Complex.I) = NormedSpace.normalize z) :
    ∃ g : ℂ → ℂ, Continuous g ∧ (∀ z, ‖g z‖ = 1) ∧
      ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → g z = NormedSpace.normalize z := by
  classical
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hk.isClosed
    ⟨K.domRestrict f, hc.domRestrict⟩
  let G := fun z ↦ Complex.exp (F z * Complex.I)
  have agree (z) (hz : z ∈ frontier U) : G z = NormedSpace.normalize z := by
    have eq : F z = f z := DFunLike.congr_fun hF (⟨z, hfr hz⟩ : K)
    exact (congrArg (fun t : ℝ ↦ Complex.exp (t * Complex.I)) eq).trans (he z (hfr hz))
  have nonzero (z : ℂ) (hz : z ∈ closure Uᶜ) : z ≠ 0 := by
    rintro rfl
    apply h0
    apply hfr
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hu, hz⟩
  refine ⟨U.piecewise G NormedSpace.normalize, continuous_piecewise agree ?_ ?_, ?_, ?_⟩
  · exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp F.continuous).mul continuous_const)).continuousOn
  · exact (continuous_norm.continuousOn.inv₀ (fun z hz ↦ norm_ne_zero_iff.mpr
      (nonzero z hz))).smul continuousOn_id
  · intro z
    by_cases hz : z ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [piecewise_eq_of_notMem _ _ _ hz]
    exact NormedSpace.norm_normalize (nonzero z (by rwa [ho.isClosed_compl.closure_eq]))
  · obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    exact ⟨R, fun z hz ↦ piecewise_eq_of_notMem _ _ _ fun h ↦
      hz.not_ge (mem_closedBall_zero_iff.mp (hR h))⟩

end Quadrisecants.Face
