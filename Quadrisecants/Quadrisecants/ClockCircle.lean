import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-! One positive traversal of the unit circle, identifying just the two endpoints. -/

noncomputable section
namespace Quadrisecants.Reclock

open Set Metric
open scoped Real unitInterval

def θ (t : I) : ℂ := Complex.exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * Complex.I)

@[fun_prop] theorem continuous_θ : Continuous θ := by
  unfold θ
  fun_prop

@[simp] theorem norm_θ (t : I) : ‖θ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem θ_zero : θ 0 = 1 := by simp [θ]

@[simp] theorem θ_one : θ 1 = 1 := by
  change (Circle.exp (2 * π * ((1 : I) : ℝ)) : ℂ) = 1
  simp

theorem range_θ : range θ = sphere 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (norm_θ t)
  intro z hz
  have hall : Circle.exp '' Icc 0 (2 * π) = univ := by
    simpa only [zero_add, Circle.exp_surjective.range_eq] using
      Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  obtain ⟨s, hs, he⟩ := hall.symm.subset (mem_univ (⟨z,hz⟩ : Circle))
  refine ⟨⟨s / (2 * π), unitInterval.div_mem hs.1 Real.two_pi_pos.le hs.2⟩, ?_⟩
  change (Circle.exp (2 * π * (s / (2 * π))) : ℂ) = z
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', he]

private theorem θ_inj {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) (he : θ s = θ t) : s = t := by
  have mem (u : I) (hu : u ≠ 1) : 2 * π * (u : ℝ) ∈ Ico 0 (2 * π) :=
    ⟨mul_nonneg Real.two_pi_pos.le u.2.1,
      mul_lt_of_lt_one_right Real.two_pi_pos (unitInterval.lt_one_iff_ne_one.mpr hu)⟩
  exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne'
    (Circle.exp_injOn_Ico (by simp : 2 * π - 0 ≤ 2 * π)
      (mem s hs) (mem t ht) (Subtype.ext he)))

theorem θ_eq_iff {s t : I} :
    θ s = θ t ↔ s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  constructor
  · intro he
    rcases eq_or_ne s 1 with rfl | hs <;> rcases eq_or_ne t 1 with rfl | ht
    · exact .inl rfl
    · exact .inr (.inr ⟨rfl, θ_inj ht zero_ne_one (by rw [← he, θ_one, θ_zero])⟩)
    · exact .inr (.inl ⟨θ_inj hs zero_ne_one (by rw [he, θ_one, θ_zero]), rfl⟩)
    · exact .inl (θ_inj hs ht he)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end Quadrisecants.Reclock
