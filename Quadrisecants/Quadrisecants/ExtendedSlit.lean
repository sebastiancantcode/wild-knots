import Quadrisecants.PairCut

/-! Append a real segment to the cut at its tip. A straightening of the
resulting arc gives two sides near the tip. -/

noncomputable section
namespace Quadrisecants.Slit

open Set

/-- The planar arc straightening statement with a prescribed parameter. -/
def Straightening : Prop :=
  ∀ (e : ℝ → ℂ), ContinuousOn e (Icc (-1) 1) → InjOn e (Icc (-1) 1) →
    ∃ H : ℂ ≃ₜ ℂ, ∀ t ∈ Icc (-1 : ℝ) 1, H (e t) = (t : ℂ)

variable {ρ a b : ℝ} {A B : Set ℂ} (D : Cut ρ a b A B)

def Cut.extension (t : ℝ) : ℂ := if t < 0 then D.g (1 + t) else (t : ℂ)

theorem Cut.extension_of_nonneg {t : ℝ} (ht : 0 ≤ t) : D.extension t = (t : ℂ) :=
  ite_eq_right ht.not_gt

theorem Cut.extension_of_nonpos {t : ℝ} (ht : t ≤ 0) : D.extension t = D.g (1 + t) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [extension, D.stop]
  exact ite_eq_left h

theorem Cut.continuousOn_extension : ContinuousOn D.extension (Icc (-1) 1) := by
  have hc : ContinuousOn (fun t => D.g (1 + t)) (Icc (-1 : ℝ) 0) := by
    refine D.cont.comp (continuous_const.add continuous_id).continuousOn ?_
    rintro t ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr zero_le_one) zero_le_one]
  exact (hc.congr fun _ ht => D.extension_of_nonpos ht.2).union_of_isClosed
    (Complex.continuous_ofReal.continuousOn.congr fun _ ht => D.extension_of_nonneg ht.1)
    isClosed_Icc isClosed_Icc

private theorem shift_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (h : t < 0) :
    1 + t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩

theorem Cut.injOn_extension : InjOn D.extension (Icc (-1) 1) := by
  have disj {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s < 0) (ht : 0 ≤ t) :
      D.extension s ≠ D.extension t := by
    rw [D.extension_of_nonpos hs'.le, D.extension_of_nonneg ht]
    intro h
    apply D.slit _ (shift_mem hs hs')
    rw [h]
    exact ⟨rfl, ht⟩
  intro s hs t ht h
  rcases lt_or_ge s 0 with hs' | hs' <;> rcases lt_or_ge t 0 with ht' | ht'
  · rw [D.extension_of_nonpos hs'.le, D.extension_of_nonpos ht'.le] at h
    exact add_left_cancel (D.inj (Ico_subset_Icc_self (shift_mem hs hs'))
      (Ico_subset_Icc_self (shift_mem ht ht')) h)
  · exact (disj hs hs' ht' h).elim
  · exact (disj ht ht' hs' h.symm).elim
  · rw [D.extension_of_nonneg hs', D.extension_of_nonneg ht'] at h
    exact Complex.ofReal_injective h

theorem Cut.image_extension :
    D.extension '' Icc (-1) 1 =
      D.g '' Ico 0 1 ∪ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases lt_or_ge t 0 with h | h
    · exact Or.inl ⟨_, shift_mem ht h, (D.extension_of_nonpos h.le).symm⟩
    · rw [D.extension_of_nonneg h]
      exact Or.inr ⟨rfl, h, ht.2⟩
  · rintro (⟨t, ⟨hl, hr⟩, rfl⟩ | ⟨hi, hl, hr⟩)
    · refine ⟨t - 1, ⟨by linarith, by linarith⟩, ?_⟩
      rw [D.extension_of_nonpos (by linarith : t - 1 ≤ 0), add_sub_cancel]
    · refine ⟨z.re, ⟨(neg_nonpos.mpr zero_le_one).trans hl, hr⟩, ?_⟩
      rw [D.extension_of_nonneg hl]
      exact Complex.ext rfl hi.symm

/-- In the disk the extended cut removes precisely the original cut and
the positive ray. The straightening takes that union to the real segment. -/
theorem Cut.chart (hs : Straightening) (hr : ρ ≤ 1) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (t : ℂ) = (t : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ →
        (z ∉ ray ∧ z ∉ D.g '' Ico 0 1 ↔ (H z).im ≠ 0 ∨ 1 < ‖H z‖) := by
  obtain ⟨H, hH⟩ := hs D.extension D.continuousOn_extension D.injOn_extension
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H (t : ℂ) = (t : ℂ) := by
    simpa only [D.extension_of_nonneg ht.1] using
      hH t ⟨(neg_nonpos.mpr zero_le_one).trans ht.1, ht.2⟩
  refine ⟨H, by simpa using hf 0 (left_mem_Icc.mpr zero_le_one), hf, ?_⟩
  intro z hz
  have he : z ∈ D.extension '' Icc (-1) 1 ↔ (H z).im = 0 ∧ ‖H z‖ ≤ 1 := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hH t ht, Complex.norm_real, Real.norm_eq_abs]
      exact ⟨rfl, abs_le.mpr ht⟩
    · rintro ⟨hi, hn⟩
      have ht : (H z).re ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
      refine ⟨_, ht, H.injective ?_⟩
      rw [hH _ ht]
      exact Complex.ext rfl hi.symm
  have hreal : z.re ≤ 1 := (Complex.re_le_norm _).trans (hz.trans hr)
  rw [D.image_extension, mem_union, or_comm] at he
  change (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) ∨ z ∈ D.g '' Ico 0 1 ↔ _ at he
  rw [and_iff_left hreal] at he
  change z ∈ ray ∨ z ∈ D.g '' Ico 0 1 ↔ _ at he
  rw [← not_or, he, not_and_or, not_le]

end Quadrisecants.Slit
