import Quadrisecants.Window

namespace Quadrisecants.Family

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compress the whole ambient space into a small closed ball without
changing that ball or introducing any new zeros. -/
private theorem radial_compression {r : ℝ} (hr : 0 < r) :
    ∃ c : E → E, Continuous c ∧ (∀ y, c y ∈ closedBall (0 : E) r) ∧
      (∀ y, c y = 0 ↔ y = 0) ∧ ∀ y ∈ ball (0 : E) r, c y = y := by
  let c := fun y : E => (r / max r ‖y‖) • y
  have hp (y : E) : 0 < max r ‖y‖ := hr.trans_le (le_max_left _ _)
  have hd (y : E) := div_pos hr (hp y)
  refine ⟨c, (continuous_const.div (continuous_const.max continuous_id.norm)
    (fun y => (hp y).ne')).smul continuous_id, ?_, ?_, ?_⟩
  · intro y
    unfold c
    rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (hd y).le]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hd y).le).trans_eq
      (div_mul_cancel₀ _ (hp y).ne')
  · intro y
    simp only [c, smul_eq_zero, (hd y).ne', false_or]
  · intro y hy
    unfold c
    rw [max_eq_left (mem_ball_zero_iff.mp hy).le, div_self hr.ne', one_smul]

/-- Invert the radial model near zero. Globally first compress into a
closed ball in the open chart image, preserving the exact zero fiber. -/
theorem Chart.retraction (H : Chart E) :
    ∃ χ : E → ℂ × ℝ, Continuous χ ∧ (∀ y, χ y = 0 ↔ y = 0) ∧
      ∃ V : Set (ℂ × ℝ), IsOpen V ∧ 0 ∈ V ∧ ∀ v ∈ V, χ (Secant.model H.ψ v) = v := by
  let m := Secant.model H.ψ
  let A := {v : ℂ × ℝ | -1 < v.2}
  have hA : IsOpen A := isOpen_lt continuous_const continuous_snd
  have ha : (0 : ℂ × ℝ) ∈ A := (neg_one_lt_zero : (-1 : ℝ) < 0)
  have m0 : m 0 = 0 := Secant.model_zero H.ψ
  have im : InjOn m A := Secant.model_injective H.inj H.unit
  have cm : Continuous m :=
    ((continuous_const.add continuous_snd).smul (H.cont.comp continuous_fst)).sub continuous_const
  have opened : IsOpen (m '' A) := H.opened A Subset.rfl hA
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (opened.mem_nhds (show (0 : E) ∈ m '' A from ⟨0, ha, m0⟩))
  obtain ⟨c, cc, bound, cz, fix⟩ := radial_compression (E := E) hr
  have lift (y : E) : ∃ v ∈ A, m v = c y := sub (bound y)
  choose χ rangeχ eq using lift
  refine ⟨χ, ?_, ?_, A ∩ m ⁻¹' ball 0 r, hA.inter (isOpen_ball.preimage cm),
    ⟨ha, show m 0 ∈ ball 0 r by rw [m0]; exact mem_ball_self hr⟩, ?_⟩
  · rw [continuous_def]
    intro W hW
    have pre : χ ⁻¹' W = c ⁻¹' (m '' (A ∩ W)) := by
      ext y
      constructor
      · exact fun hy => ⟨χ y, ⟨rangeχ y, hy⟩, eq y⟩
      · rintro ⟨v, ⟨hv, hw⟩, he⟩
        exact (show χ y ∈ W by rw [im (rangeχ y) hv ((eq y).trans he.symm)]; exact hw)
    rw [pre]
    exact (H.opened _ inter_subset_left (hA.inter hW)).preimage cc
  · intro y
    rw [← im.eq_iff (rangeχ y) ha, eq y, m0, cz]
  · intro v hv
    exact im (rangeχ (m v)) hv.1 ((eq _).trans (fix _ hv.2))

end Quadrisecants.Family
