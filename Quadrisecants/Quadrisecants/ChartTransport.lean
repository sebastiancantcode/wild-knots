import Quadrisecants.ChartRetraction
import Quadrisecants.SpinTransport

namespace Quadrisecants.Family

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- One positive shrink factor puts the full compact family into the
neighborhood where the inverse of the chart is exact. -/
private theorem shrink_family {f : X → ℂ × ℝ} (hf : Continuous f)
    {V : Set (ℂ × ℝ)} (hv : IsOpen V) (hz : 0 ∈ V) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x, δ • f x ∈ V := by
  let g := fun p : ℝ × X => p.1 • f p.2
  have cg : Continuous g := continuous_fst.smul (hf.comp continuous_snd)
  have sub : {(0 : ℝ)} ×ˢ (univ : Set X) ⊆ g ⁻¹' V := by
    rintro ⟨s, x⟩ ⟨(rfl : s = 0), _⟩
    change (0 : ℝ) • f x ∈ V
    rwa [zero_smul]
  obtain ⟨U, W, ho, _, hU, hW, hw⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (hv.preimage cg) sub
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hU (mem_singleton _)))
  obtain ⟨δ, hd, he⟩ := exists_between (lt_min hr zero_lt_one)
  obtain ⟨hdr, hd1⟩ := lt_min_iff.mp he
  exact ⟨δ, ⟨hd, hd1⟩, fun x =>
    hw (a := (δ, x)) ⟨h ⟨hl.trans hd, hdr⟩, hW (mem_univ x)⟩⟩

/-- Shrink the family in positive radial coordinates. The original and
retracted families agree at the small end and both avoid zero throughout. -/
theorem Chart.detect (H : Chart E) (f : X → ℂ × ℝ) (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (hl : ∀ x, -1 < (f x).2) :
    ∃ χ : E → ℂ × ℝ, Continuous χ ∧ (∀ y, χ y = 0 ↔ y = 0) ∧
      (Spin.Section (fun x => χ (Secant.model H.ψ (f x))) ↔ Spin.Section f) := by
  obtain ⟨χ, cχ, hχ, V, hv, hz, inv⟩ := H.retraction
  obtain ⟨δ, ⟨hd, hd1⟩, small⟩ := shrink_family hf hv hz
  let s := fun t : unitInterval => max δ (1 - (t : ℝ))
  have cs : Continuous s := continuous_const.max (continuous_const.sub continuous_subtype_val)
  have pos (t : unitInterval) : 0 < s t := hd.trans_le (le_max_left _ _)
  have le (t : unitInterval) : s t ≤ 1 := max_le hd1.le (sub_le_self _ t.2.1)
  let g := fun p : X × unitInterval => s p.2 • f p.1
  have cg : Continuous g := (cs.comp continuous_snd).smul (hf.comp continuous_fst)
  have ng (p) : g p ≠ 0 := smul_ne_zero (pos p.2).ne' (hn p.1)
  have lg (p) : -1 < (g p).2 := by
    change -1 < s p.2 * (f p.1).2
    linarith only [le p.2, mul_lt_mul_of_pos_left (hl p.1) (pos p.2)]
  let m := Secant.model H.ψ
  have cm : Continuous m :=
    ((continuous_const.add continuous_snd).smul (H.cont.comp continuous_fst)).sub continuous_const
  have nm (p) : χ (m (g p)) ≠ 0 := by
    intro h
    apply ng p
    exact Secant.model_injective H.inj H.unit (lg p) (neg_one_lt_zero : (-1 : ℝ) < 0)
      (((hχ _).mp h).trans (Secant.model_zero H.ψ).symm)
  have g0 (x) : g (x, 0) = f x := by simp [g, s, max_eq_right hd1.le]
  have g1 (x) : χ (m (g (x, 1))) = g (x, 1) := by
    apply inv
    simpa [g, s, max_eq_left hd.le] using small x
  have first := Spin.transport g cg ng
  have second := Spin.transport (fun p => χ (m (g p))) (cχ.comp (cm.comp cg)) nm
  simp only [g0, g1] at first second
  exact ⟨χ, cχ, hχ, second.trans first.symm⟩

end Quadrisecants.Family
