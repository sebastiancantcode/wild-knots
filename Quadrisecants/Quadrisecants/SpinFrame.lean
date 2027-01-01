import Quadrisecants.SpinMatrix

/-!
# Change of frame in the spin line

For the ordered pair of frames w and z, the transition scalar carries w
to z. The formula uses the Hermitian product and requires no choice of a
nonzero coordinate on the overlap.
-/

namespace Quadrisecants.Spin

open scoped ComplexConjugate

variable {v : ℂ × ℝ} {w z u : ℂ × ℂ} {a : ℂ}

def Frame (v : ℂ × ℝ) (w : ℂ × ℂ) : Prop :=
  w ≠ 0 ∧ project v w = (2 * radius v : ℝ) • w

theorem exists_frame (hv : v ≠ 0) : ∃ w, Frame v w := by
  obtain ⟨w, hw⟩ := exists_vector hv
  exact ⟨project v w, hw, square _ _⟩

theorem complex_linear (v : ℂ × ℝ) (w : ℂ × ℂ) (a : ℂ) :
    project v (a • w) = a • project v w := by
  apply Prod.ext <;> simp only [project, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem Frame.smul (hw : Frame v w) (ha : a ≠ 0) : Frame v (a • w) := by
  refine ⟨smul_ne_zero ha hw.1, ?_⟩
  rw [complex_linear, hw.2, smul_comm]

/-- The alternating product of two eigenvectors at the trace vanishes
when the trace is nonzero. -/
private theorem wedge {A B C D t : ℂ} (ht : t ≠ 0) (tr : t = A + D)
    (w₁ : A * w.1 + B * w.2 = t * w.1) (w₂ : C * w.1 + D * w.2 = t * w.2)
    (z₁ : A * z.1 + B * z.2 = t * z.1) (z₂ : C * z.1 + D * z.2 = t * z.2) :
    w.1 * z.2 = w.2 * z.1 := by
  apply mul_left_cancel₀ ht
  linear_combination -z.2 * w₁ + z.1 * w₂ + w.2 * z₁ - w.1 * z₂ -
    (w.1 * z.2 - w.2 * z.1) * tr

theorem Frame.dependent (hw : Frame v w) (hz : Frame v z) (hv : v ≠ 0) :
    w.1 * z.2 = w.2 * z.1 := by
  have tr : ((2 * radius v : ℝ) : ℂ) =
      ((radius v + v.2 : ℝ) : ℂ) + ((radius v - v.2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    ring
  have hn : ((2 * radius v : ℝ) : ℂ) ≠ 0 :=
    fun he => (mul_pos two_pos (positive hv)).ne' (Complex.ofReal_eq_zero.mp he)
  refine wedge (B := conj v.1) (C := v.1) hn tr ?_ ?_ ?_ ?_
  · simpa only [project, Prod.smul_fst, Complex.real_smul] using congrArg Prod.fst hw.2
  · simpa only [project, Prod.smul_snd, Complex.real_smul] using congrArg Prod.snd hw.2
  · simpa only [project, Prod.smul_fst, Complex.real_smul] using congrArg Prod.fst hz.2
  · simpa only [project, Prod.smul_snd, Complex.real_smul] using congrArg Prod.snd hz.2

noncomputable def dot (w z : ℂ × ℂ) : ℂ := conj w.1 * z.1 + conj w.2 * z.2

noncomputable def ratio (w z : ℂ × ℂ) : ℂ := dot w z / dot w w

theorem ratio_formula (w z : ℂ × ℂ) :
    ratio w z = (conj w.1 * z.1 + conj w.2 * z.2) / (conj w.1 * w.1 + conj w.2 * w.2) := rfl

theorem dot_self_ne_zero (hw : w ≠ 0) : dot w w ≠ 0 := by
  rw [dot, mul_comm (conj w.1), mul_comm (conj w.2), Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  intro h
  apply hw
  have he := Complex.ofReal_eq_zero.mp h
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h₁)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))

theorem ratio_smul (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) :
    ratio w z • w = z := by
  have hd := hw.dependent hz hv
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ratio,
    div_mul_eq_mul_div, div_eq_iff (dot_self_ne_zero hw.1)] <;> unfold dot
  · linear_combination conj w.2 * hd
  · linear_combination -conj w.1 * hd

theorem ratio_unique (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z)
    (he : a • w = z) : a = ratio w z :=
  smul_left_injective ℂ hw.1 (he.trans (ratio_smul hv hw hz).symm)

theorem existsUnique_smul (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) :
    ∃! a : ℂ, a • w = z :=
  ⟨ratio w z, ratio_smul hv hw hz, fun _ => ratio_unique hv hw hz⟩

theorem ratio_ne_zero (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) :
    ratio w z ≠ 0 := by
  intro he
  have h := ratio_smul hv hw hz
  rw [he, zero_smul] at h
  exact hz.1 h.symm

theorem ratio_self (hw : w ≠ 0) : ratio w w = 1 := div_self (dot_self_ne_zero hw)

theorem ratio_mul (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) (hu : Frame v u) :
    ratio w z * ratio z u = ratio w u := by
  apply ratio_unique hv hw hu
  rw [mul_comm, mul_smul, ratio_smul hv hw hz, ratio_smul hv hz hu]

theorem ratio_inv (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) :
    (ratio w z)⁻¹ = ratio z w :=
  (mul_eq_one_iff_inv_eq₀ (ratio_ne_zero hv hw hz)).mp
    ((ratio_mul hv hw hz hw).trans (ratio_self hw.1))

theorem ratio_smul_right (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) (ha : a ≠ 0) :
    ratio w (a • z) = a * ratio w z := by
  symm
  apply ratio_unique hv hw (hz.smul ha)
  rw [mul_smul, ratio_smul hv hw hz]

theorem ratio_smul_left (hv : v ≠ 0) (hw : Frame v w) (hz : Frame v z) (ha : a ≠ 0) :
    ratio (a • w) z = ratio w z / a := by
  symm
  apply ratio_unique hv (hw.smul ha) hz
  rw [← mul_smul, div_mul_cancel₀ _ ha, ratio_smul hv hw hz]

variable {X : Type*} [TopologicalSpace X] {f g : X → ℂ × ℂ} {S : Set X}

theorem dot_cont : Continuous (Function.uncurry dot) := by
  unfold Function.uncurry dot
  fun_prop

theorem ratio_continuous (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, f x ≠ 0) : Continuous (fun x => ratio (f x) (g x)) :=
  (dot_cont.comp (hf.prodMk hg)).div (dot_cont.comp (hf.prodMk hf))
    (fun x => dot_self_ne_zero (hn x))

theorem ratio_continuousOn (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hn : ∀ x ∈ S, f x ≠ 0) : ContinuousOn (fun x => ratio (f x) (g x)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢
  exact ratio_continuous hf hg (fun x => hn x x.property)

theorem ratio_cont : ContinuousOn (Function.uncurry ratio)
    {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ≠ 0} :=
  ratio_continuousOn continuous_fst.continuousOn continuous_snd.continuousOn (fun _ h => h)

end Quadrisecants.Spin
