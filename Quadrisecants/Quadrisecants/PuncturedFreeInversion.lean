import Quadrisecants.PuncturedFreeMove

/-!
# Inversion at a chosen puncture

First move the center to one puncture by a map supported in the
smaller ball. The punctured disk then corresponds, under inversion,
to the exterior of a closed disk with finitely many further punctures.
-/

namespace Quadrisecants.PuncturedFree
open Set Metric
noncomputable section

variable {K : Set ℂ} {r : ℝ}

private theorem flip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) b \ closedBall 0 a) :
    x⁻¹ ∈ ball (0 : ℂ) a⁻¹ \ closedBall 0 b⁻¹ := by
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
  have h := ha.trans hx.2
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, norm_inv]
  exact ⟨(inv_lt_inv₀ h ha).mpr hx.2, (inv_lt_inv₀ hb h).mpr hx.1⟩

def annulus_inv (hr : 0 < r) :
    ↥(ball (0 : ℂ) r⁻¹ \ closedBall 0 1) ≃ₜ ↥(ball (0 : ℂ) 1 \ closedBall 0 r) where
  toFun x := ⟨x.val⁻¹, by simpa using flip zero_lt_one (inv_pos.mpr hr) x.property⟩
  invFun y := ⟨y.val⁻¹, by simpa using flip hr zero_lt_one y.property⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.inv₀
    intro x hx
    apply x.property.2
    rw [hx]
    exact mem_closedBall_self zero_le_one
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.inv₀
    intro x hx
    apply x.property.2
    rw [hx]
    exact mem_closedBall_self hr.le

theorem invert (hf : K.Finite) (hn : K.Nonempty) (sub : K ⊆ ball 0 r)
    (hr : 0 < r) (h1 : r < 1) :
    ∃ J : Set ℂ, J.Finite ∧ (∀ z ∈ J, r⁻¹ < ‖z‖) ∧
      ∃ d : ↥(univ \ (closedBall (0 : ℂ) 1 ∪ J)) ≃ₜ ↥(ball (0 : ℂ) 1 \ K),
        ∀ (x : ↥(ball (0 : ℂ) r⁻¹ \ closedBall 0 1)) (y : ↥(univ \ (closedBall (0 : ℂ) 1 ∪ J))),
          x.val = y.val → (annulus_inv hr x).val = (d y).val := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨e, e0, fix⟩ := move (sub hp)
  let J := (fun x : ℂ => x⁻¹) '' ((e ⁻¹' K) \ {0})
  let T := univ \ (closedBall (0 : ℂ) 1 ∪ J)
  have outside (x : ℂ) (h : e x ∈ K) : ‖x‖ < r := by
    by_contra! hx
    rw [fix x hx] at h
    exact hx.not_gt (mem_ball_zero_iff.mp (sub h))
  have hj : J.Finite := ((hf.preimage e.injective.injOn).sdiff (t := {0})).image _
  have far : ∀ z ∈ J, r⁻¹ < ‖z‖ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.mpr hx.2)).mpr (outside x hx.1)
  have ge (x : T) : 1 < ‖x.val‖ :=
    lt_of_not_ge fun h => x.property.2 (Or.inl (mem_closedBall_zero_iff.mpr h))
  have nz (y : ↥(ball (0 : ℂ) 1 \ K)) : e.symm y.val ≠ 0 := by
    intro h
    have eq := e.apply_symm_apply y.val
    rw [h, e0] at eq
    exact y.property.2 (eq ▸ hp)
  have inv_lt {z : ℂ} (hz : 1 < ‖z‖) : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have fw (x : T) : e x.val⁻¹ ∈ ball (0 : ℂ) 1 \ K := by
    constructor
    · rw [mem_ball_zero_iff]
      by_contra! h
      have eq := e.injective (fix _ (h1.le.trans h))
      exact (inv_lt (ge x)).not_ge (by rwa [eq] at h)
    · intro h
      exact x.property.2 (Or.inr ⟨x.val⁻¹, ⟨h, inv_ne_zero
        (norm_pos_iff.mp (zero_lt_one.trans (ge x)))⟩, inv_inv _⟩)
  have bw (y : ↥(ball (0 : ℂ) 1 \ K)) : (e.symm y.val)⁻¹ ∈ T := by
    have small : ‖e.symm y.val‖ < 1 := by
      by_contra! h
      have eq := fix _ (h1.le.trans h)
      rw [e.apply_symm_apply] at eq
      exact (mem_ball_zero_iff.mp y.property.1).not_ge (by rwa [← eq] at h)
    refine ⟨mem_univ _, ?_⟩
    rintro (h | ⟨z, hz, he⟩)
    · have large : 1 < ‖(e.symm y.val)⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr (nz y))).mpr small
      exact large.not_ge (mem_closedBall_zero_iff.mp h)
    · have eq : z = e.symm y.val := inv_injective he
      have k : e z ∈ K := hz.1
      rw [eq, e.apply_symm_apply] at k
      exact y.property.2 k
  refine ⟨J, hj, far,
    { toFun := fun x => ⟨_, fw x⟩
      invFun := fun y => ⟨_, bw y⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := (e.continuous.comp (continuous_subtype_val.inv₀
        fun x => norm_pos_iff.mp (zero_lt_one.trans (ge x)))).subtype_mk _
      continuous_invFun := ((e.symm.continuous.comp continuous_subtype_val).inv₀ nz).subtype_mk _ },
    ?_⟩
  intro x y hxy
  change x.val⁻¹ = e y.val⁻¹
  rw [← hxy]
  exact (fix _ (le_of_lt (lt_of_not_ge fun h =>
    (annulus_inv hr x).property.2 (mem_closedBall_zero_iff.mpr h)))).symm

end
end Quadrisecants.PuncturedFree
