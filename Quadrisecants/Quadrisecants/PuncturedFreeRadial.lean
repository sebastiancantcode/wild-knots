import Quadrisecants.VanKampenCollar
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Module

/-!
# Radial equivalence of a punctured convex set

The deleted disk can have radius zero. All projections onto the unit
circle use the same direction, independently of the outer boundary.
-/

namespace Quadrisecants.PuncturedFree
open Metric Set VanKampen
open scoped ContinuousMap
noncomputable section

variable {U : Set ℂ} {c : ℂ} {a r : ℝ}

structure Shell (U : Set ℂ) (c : ℂ) (a : ℝ) where
  cv : Convex ℝ U
  ha : 0 ≤ a
  r : ℝ
  hr : a < r
  inside : sphere c r ⊆ U

namespace Shell

variable (S : Shell U c a)
local notation "D" => (U \ closedBall c a : Set ℂ)

theorem gt (x : D) : a < ‖x.val - c‖ := by
  rw [← dist_eq_norm]
  exact lt_of_not_ge fun h => x.property.2 (mem_closedBall.mpr h)

include S in
theorem pos (x : D) : 0 < ‖x.val - c‖ := S.ha.trans_lt (gt x)

def project : C(↥D,Circle) where
  toFun x := ⟨‖x.val - c‖⁻¹ • (x.val - c), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (S.pos x).le),
      inv_mul_cancel₀ (S.pos x).ne']⟩
  continuous_toFun := by
    have h : Continuous (fun x : ↥D => x.val - c) :=
      continuous_subtype_val.sub continuous_const
    exact ((h.norm.inv₀ fun x => (S.pos x).ne').smul h).subtype_mk _

theorem radial_dist (z : Circle) {t : ℝ} (ht : 0 ≤ t) :
    dist (c + t • (z : ℂ)) c = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht, z.norm_coe, mul_one]

def embed : C(Circle,↥D) where
  toFun z := ⟨c + S.r • (z : ℂ), by
    have e := radial_dist (c := c) z (S.ha.trans S.hr.le)
    exact ⟨S.inside (mem_sphere.mpr e), fun h => S.hr.not_ge (e ▸ mem_closedBall.mp h)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact (continuous_const (y := c)).add ((continuous_const (y := S.r)).smul h)

theorem recover (x : D) : c + ‖x.val - c‖ • (S.project x : ℂ) = x.val := by
  change c + ‖x.val - c‖ • ‖x.val - c‖⁻¹ • (x.val - c) = x.val
  rw [← mul_smul, mul_inv_cancel₀ (S.pos x).ne', one_smul, add_sub_cancel]

theorem slide (u : unitInterval) (x : D) :
    c + ((1 - u.val) * S.r + u.val * ‖x.val - c‖) • (S.project x : ℂ) ∈ D := by
  have l : 0 ≤ 1 - u.val := sub_nonneg.mpr u.property.2
  have t : 1 - u.val + u.val = 1 := sub_add_cancel _ _
  have h : a < (1 - u.val) * S.r + u.val * ‖x.val - c‖ :=
    convex_Ioi a S.hr (gt x) l u.property.1 t
  constructor
  · have e := S.cv (S.embed (S.project x)).property.1 x.property.1 l u.property.1 t
    change (1 - u.val) • (c + S.r • (S.project x : ℂ)) + u.val • x.val ∈ U at e
    convert e using 1
    calc
      _ = (1 - u.val) • (c + S.r • (S.project x : ℂ)) +
          u.val • (c + ‖x.val - c‖ • (S.project x : ℂ)) := by module
      _ = _ := by rw [S.recover]
  · intro e
    exact h.not_ge ((radial_dist (c := c) (S.project x) (S.ha.trans h.le)).symm.trans_le
      (mem_closedBall.mp e))

def equiv : ↥D ≃ₕ Circle where
  toFun := S.project
  invFun := S.embed
  left_inv := by
    refine ⟨⟨⟨fun p => ⟨_, S.slide p.1 p.2⟩, ?_⟩, ?_, ?_⟩⟩
    · apply Continuous.subtype_mk
      have h : Continuous (fun x : ↥D => (S.project x : ℂ)) :=
        continuous_subtype_val.comp S.project.continuous
      fun_prop
    · intro x
      apply Subtype.ext
      change c + ((1 - (0 : ℝ)) * S.r + 0 * _) • _ = c + S.r • (S.project x : ℂ)
      rw [sub_zero, one_mul, zero_mul, add_zero]
    · intro x
      apply Subtype.ext
      change c + ((1 - (1 : ℝ)) * S.r + 1 * _) • _ = x.val
      rw [sub_self, zero_mul, one_mul, zero_add, S.recover]
  right_inv := by
    suffices S.project.comp S.embed = ContinuousMap.id Circle by rw [this]
    ext z
    change ‖c + S.r • (z : ℂ) - c‖⁻¹ • (c + S.r • (z : ℂ) - c) = (z : ℂ)
    have h := S.ha.trans_lt S.hr
    rw [add_sub_cancel_left, norm_smul_of_nonneg h.le, z.norm_coe, mul_one, ← mul_smul,
      inv_mul_cancel₀ h.ne', one_smul]

end Shell

theorem connected {D : Set ℂ} (e : ↥D ≃ₕ Circle) : IsPathConnected D := by
  obtain ⟨H⟩ := e.left_inv
  have j (x : D) : Joined (e.symm (e x)) x :=
    ⟨⟨⟨fun t => H (t,x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.map_zero_left x, H.map_one_left x⟩⟩
  refine isPathConnected_iff_pathConnectedSpace.mpr ⟨⟨e.symm 1⟩, fun x y => ?_⟩
  exact (j x).symm.trans (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans
    (j y))

def cyclic {D : Set ℂ} (e : ↥D ≃ₕ Circle) (x : D) :
    FundamentalGroup ↥D x ≃* Multiplicative ℤ :=
  let f := e.trans (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.toHomotopyEquiv
  (induced f x).trans (AddCircle.windingNumberIso (f x))

end
end Quadrisecants.PuncturedFree
