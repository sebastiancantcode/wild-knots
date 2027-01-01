import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-! The angular projection at infinity cannot extend over the plane.
A global argument would lift the parametrization of a large circle to the
identity on the real line, contradicting its periodicity. -/

namespace Quadrisecants.Separator

theorem no_plane_angle {f : ℂ → ℂ} {R : ℝ} (hc : Continuous f)
    (hn : ∀ z, ‖f z‖ = 1) (hout : ∀ z, R < ‖z‖ → f z = ‖z‖⁻¹ • z) : False := by
  obtain ⟨r,hr⟩ := exists_gt (max R 0)
  have rp : 0 < r := (le_max_right _ _).trans_lt hr
  have hR : R < r := (le_max_left _ _).trans_lt hr
  let p := fun t : ℝ => r • (Circle.exp t : ℂ)
  have cp : Continuous p := by
    unfold p
    fun_prop
  let F : C(ℂ,Circle) := ⟨fun z => ⟨f z,mem_sphere_zero_iff_norm.mpr (hn z)⟩,
    hc.subtype_mk _⟩
  have hp (t : ℝ) : F (p t) = Circle.exp t := by
    have hnorm : ‖p t‖ = r := by
      rw [show p t = r • (Circle.exp t : ℂ) from rfl,norm_smul,
        Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_pos rp]
    apply Subtype.ext
    change f (p t) = (Circle.exp t : ℂ)
    rw [hout _ (hR.trans_eq hnorm.symm),hnorm]
    exact inv_smul_smul₀ rp.ne' _
  obtain ⟨G,⟨hg,hlift⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F (p 0) 0 (hp 0).symm
  have hcomp : Circle.exp ∘ (G ∘ p) = Circle.exp ∘ id := by
    funext t
    exact (congrFun hlift (p t)).trans (hp t)
  have eq : G ∘ p = id := Circle.isCoveringMap_exp.eq_of_comp_eq
    (G.continuous.comp cp) continuous_id hcomp 0 hg
  have loop : p (2 * Real.pi) = p 0 := by simp [p]
  have ht : G (p (2 * Real.pi)) = 2 * Real.pi := congrFun eq _
  rw [loop,hg] at ht
  exact (mul_pos two_pos Real.pi_pos).ne ht

end Quadrisecants.Separator
