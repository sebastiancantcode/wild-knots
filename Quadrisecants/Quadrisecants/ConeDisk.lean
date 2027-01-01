import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Extend a homeomorphism of the boundary circle over the closed disk
while prescribing the image of one interior point. -/

namespace Quadrisecants.Double

open Metric NormedSpace

noncomputable abbrev Disk := closedBall (0 : ℂ) 1

private noncomputable abbrev Rim := sphere (0 : ℂ) 1

private def center : Disk := ⟨0, by simp [Disk]⟩

theorem move_center (p : Disk) (hp : (p : ℂ) ∈ ball 0 1) :
    ∃ e : ↥Disk ≃ₜ ↥Disk, (e ⟨0, by simp [Disk]⟩ : ℂ) = p.val ∧
      ∀ x : Disk, (x : ℂ) ∈ sphere 0 1 → e x = x := by
  have hp' : ‖p.val‖ < 1 := mem_ball_zero_iff.mp hp
  let g (x : ℂ) := x + (1 - ‖x‖) • p.val
  have hm (x : Disk) : g x ∈ Disk := by
    have hx := mem_closedBall_zero_iff.mp x.property
    apply mem_closedBall_zero_iff.mpr
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hx) hp'.le) _).trans_eq
      (add_sub_cancel _ _)
  have hi : Function.Injective g := by
    intro x y h
    by_contra hne
    have he := congrArg (fun z => z - (y + (1 - ‖x‖) • p.val)) h
    change (x + (1 - ‖x‖) • p.val) - (y + (1 - ‖x‖) • p.val) =
      (y + (1 - ‖y‖) • p.val) - (y + (1 - ‖x‖) • p.val) at he
    rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← sub_smul,
      sub_sub_sub_cancel_left] at he
    apply (lt_irrefl ‖x - y‖)
    calc
      ‖x - y‖ = |‖x‖ - ‖y‖| * ‖p.val‖ := by
        exact (congrArg norm he).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖x - y‖ * ‖p.val‖ := mul_le_mul_of_nonneg_right
        (abs_norm_sub_norm_le x y) (norm_nonneg _)
      _ < ‖x - y‖ := mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hp'
  let F (x : Disk) : Disk := ⟨g x, hm x⟩
  have hs : Function.Surjective F := by
    intro y
    let d (r : ℝ) := ‖y.val - (1 - r) • p.val‖ - r
    have hd : Continuous d := by unfold d; fun_prop
    have h0 : 0 ≤ d 0 := by simp [d]
    have h1 : d 1 ≤ 0 := by
      simpa [d] using mem_closedBall_zero_iff.mp y.property
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn ⟨h1, h0⟩
    let x := y.val - (1 - r) • p.val
    have hx : ‖x‖ = r := sub_eq_zero.mp he
    refine ⟨⟨x, mem_closedBall_zero_iff.mpr (hx.le.trans hr.2)⟩, Subtype.ext ?_⟩
    change x + (1 - ‖x‖) • p.val = y.val
    rw [hx]
    exact sub_add_cancel _ _
  let E := Equiv.ofBijective F ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), hs⟩
  have hc : Continuous E := by
    have hg : Continuous g := by unfold g; fun_prop
    exact (hg.comp continuous_subtype_val).subtype_mk _
  refine ⟨hc.homeoOfEquivCompactToT2, ?_, ?_⟩
  · change g 0 = p.val
    simp [g]
  intro x hx
  apply Subtype.ext
  change g x = x.val
  simp [g, mem_sphere_zero_iff_norm.mp hx]

private noncomputable def dir (z : ℂ) (hz : z ≠ 0) : Rim :=
  ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩

private noncomputable def cone (h : ↥Rim ≃ₜ ↥Rim) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0 else ‖z‖ • (h (dir z hz)).val

private theorem cone_norm (h : ↥Rim ≃ₜ ↥Rim) (z : ℂ) : ‖cone h z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, cone]
  rw [cone, dite_eq_right hz, norm_smul, Real.norm_eq_abs, abs_norm,
    mem_sphere_zero_iff_norm.mp (h (dir z hz)).property, mul_one]

private theorem cone_cont (h : ↥Rim ≃ₜ ↥Rim) : Continuous (cone h) := by
  have hoff : ContinuousOn (cone h) ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let D := ({0}ᶜ : Set ℂ)
    let u : D → Rim := fun z => dir z z.property
    have hu : Continuous u := by
      have hv : Continuous (fun z : D => NormedSpace.normalize z.val) :=
        (continuous_subtype_val.norm.inv₀
          (fun z : D => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val
      exact hv.subtype_mk _
    have hc := continuous_subtype_val.comp (h.continuous.comp hu)
    apply (continuous_subtype_val.norm.smul hc).congr
    intro z
    change ‖z.val‖ • (h (u z)).val = cone h z.val
    rw [cone, dite_eq_right (show z.val ≠ 0 from z.property)]
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x hx
    rw [show cone h 0 = 0 by simp [cone], dist_zero_right, cone_norm]
    rwa [dist_zero_right] at hx
  exact hoff.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz)

private theorem cone_inv (h : ↥Rim ≃ₜ ↥Rim) (z : ℂ) : cone h.symm (cone h z) = z := by
  by_cases hz : z = 0
  · simp [hz, cone]
  have hn : cone h z ≠ 0 := norm_ne_zero_iff.mp (by rw [cone_norm]; exact norm_ne_zero_iff.mpr hz)
  have hd : dir (cone h z) hn = h (dir z hz) := by
    apply Subtype.ext
    change NormedSpace.normalize (cone h z) = _
    rw [cone, dite_eq_right hz, normalize_smul_of_pos (norm_pos_iff.mpr hz)]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (h (dir z hz)).property)
  rw [cone, dite_eq_right hn, hd, h.symm_apply_apply, cone_norm]
  exact norm_smul_normalize z

private noncomputable def coneMap (h : ↥Rim ≃ₜ ↥Rim) (x : Disk) : Disk :=
  ⟨cone h x, mem_closedBall_zero_iff.mpr ((cone_norm h x).le.trans
    (mem_closedBall_zero_iff.mp x.property))⟩

private noncomputable def coneHomeo (h : ↥Rim ≃ₜ ↥Rim) : ↥Disk ≃ₜ ↥Disk where
  toFun := coneMap h
  invFun := coneMap h.symm
  left_inv x := Subtype.ext (cone_inv h x)
  right_inv x := Subtype.ext (cone_inv h.symm x)
  continuous_toFun := ((cone_cont h).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cone_cont h.symm).comp continuous_subtype_val).subtype_mk _

theorem extend_boundary (h : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(sphere (0 : ℂ) 1))
    (p q : Disk) (hp : (p : ℂ) ∈ ball 0 1) (hq : (q : ℂ) ∈ ball 0 1) :
    ∃ e : ↥Disk ≃ₜ ↥Disk, e p = q ∧ ∀ (z : Disk) (hz : (z : ℂ) ∈ sphere 0 1),
      (e z : ℂ) = (h ⟨z.val, hz⟩ : ℂ) := by
  obtain ⟨P, hP, hpfix⟩ := move_center p hp
  obtain ⟨Q, hQ, hqfix⟩ := move_center q hq
  refine ⟨(P.symm.trans (coneHomeo h)).trans Q, ?_, ?_⟩
  · have hp0 : P.symm p = center := P.symm_apply_eq.mpr (Subtype.ext hP.symm)
    have hzero : coneHomeo h center = center := by
      apply Subtype.ext
      change cone h 0 = 0
      simp [cone]
    change Q (coneHomeo h (P.symm p)) = q
    rw [hp0, hzero]
    exact Subtype.ext hQ
  intro z hz
  have hzp : P.symm z = z := P.symm_apply_eq.mpr (hpfix z hz).symm
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hne : z.val ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  have hd : dir z.val hne = ⟨z.val, hz⟩ := Subtype.ext (normalize_eq_self_of_norm_eq_one hn)
  have he : (coneHomeo h z).val = (h ⟨z.val, hz⟩).val := by
    change cone h z.val = _
    rw [cone, dite_eq_right hne, hd, hn, one_smul]
  have hs : (coneHomeo h z).val ∈ sphere (0 : ℂ) 1 := he.symm ▸ (h ⟨z.val, hz⟩).property
  change (Q (coneHomeo h (P.symm z))).val = _
  rw [hzp, hqfix _ hs, he]

end Quadrisecants.Double
