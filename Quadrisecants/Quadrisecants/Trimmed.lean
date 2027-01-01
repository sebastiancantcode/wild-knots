import Quadrisecants.Entrance
import Quadrisecants.SlitPolar

namespace Quadrisecants.Slit

open Set

/-- After its last visit to the circle, a path approaching the tip off the slit
meets the strip boundary only at a single point on the entrance side. -/
theorem trimmed {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) (he : γ 1 = 0) {ρ : ℝ}
    (hp : 0 < ρ) (hi : ρ < ‖γ 0‖)
    (hoff : ∀ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ ≤ ρ → ¬ ((γ t).im = 0 ∧ 0 ≤ (γ t).re)) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1, polar ρ (0, a) = γ r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, polar ρ (0, t) ∈ γ '' Icc r 1 ↔ t = a) ∧
      (∀ s : ℝ, 0 ≤ s →
        polar ρ (s, 0) ∉ γ '' Icc r 1 ∧ polar ρ (s, 1) ∉ γ '' Icc r 1) ∧
      (∀ t ∈ Ico r 1, ‖γ t‖ ≤ ρ ∧ ¬ ((γ t).im = 0 ∧ 0 ≤ (γ t).re)) := by
  obtain ⟨r, hr, hnorm, hlast⟩ := trim h he hp hi
  obtain ⟨a, ha, hentry⟩ := entrance (hoff r hr hnorm.le)
  have hstart : polar ρ (0, a) = γ r := by
    simpa only [polar, neg_zero, Real.exp_zero, mul_one, hnorm] using hentry
  have hinside (t) (ht : t ∈ Ico r 1) :
      ‖γ t‖ ≤ ρ ∧ ¬ ((γ t).im = 0 ∧ 0 ≤ (γ t).re) := by
    have hle : ‖γ t‖ ≤ ρ := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact hnorm.le
      · exact (hlast t ⟨hlt, ht.2.le⟩).le
    exact ⟨hle, hoff t ⟨hr.1.trans ht.1, ht.2⟩ hle⟩
  have hside (s : ℝ) :
      polar ρ (s, 0) ∉ γ '' Icc r 1 ∧ polar ρ (s, 1) ∉ γ '' Icc r 1 := by
    rw [polar_zero, polar_one, and_self]
    rintro ⟨t, ht, htγ⟩
    have hpos := mul_pos hp (Real.exp_pos (-s))
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hpos.ne' (Complex.ofReal_eq_zero.mp (htγ.symm.trans he))
    · apply (hinside t ⟨ht.1, hlt⟩).2
      rw [htγ]
      exact ⟨Complex.ofReal_im _, hpos.le⟩
  refine ⟨r, hr, a, ha, hstart, ?_, fun s _ ↦ hside s, hinside⟩
  intro t ht
  constructor
  · intro hmem
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun heq ↦ (hside 0).1 (heq.symm ▸ hmem),
       ht.2.lt_of_ne fun heq ↦ (hside 0).2 (heq ▸ hmem)⟩
    obtain ⟨u, hu, huγ⟩ := hmem
    have hur : r = u := by
      apply hu.1.eq_of_not_lt
      intro hlt
      have hl := hlast u ⟨hlt, hu.2⟩
      simp [huγ, norm_polar hp] at hl
    have hpol : polar ρ (0, t) = polar ρ (0, a) := by rw [← huγ, hstart, hur]
    exact congrArg Prod.snd (polar_injective hp ht' ha hpol)
  · rintro rfl
    exact ⟨r, left_mem_Icc.mpr hr.2.le, hstart.symm⟩

end Quadrisecants.Slit
