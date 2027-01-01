import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Continuous arguments on compact subsets of the real line.
On each short interval a rotation gives a branch. Consecutive pieces
can be adjusted by a constant at their shared endpoint. -/

namespace Quadrisecants.Face

open Set

private def HasAngle (p : ℝ → ℂ) (A : Set ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f A ∧
    ∀ t ∈ A, Complex.exp (f t * Complex.I) = p t

private lemma HasAngle.join {p : ℝ → ℂ} {A B : Set ℝ}
    (hA : HasAngle p A) (hB : HasAngle p B)
    (ca : IsClosed A) (cb : IsClosed B) (hs : (A ∩ B).Subsingleton) :
    HasAngle p (A ∪ B) := by
  classical
  obtain ⟨f,hf,ef⟩ := hA
  obtain ⟨g,hg,eg⟩ := hB
  have shift : ∃ c : ℝ, Complex.exp (c * Complex.I) = 1 ∧
      ∀ t ∈ A ∩ B, g t + c = f t := by
    rcases (A ∩ B).eq_empty_or_nonempty with he | ⟨s,h⟩
    · exact ⟨0,by simp,by simp [he]⟩
    refine ⟨f s - g s,?_,?_⟩
    · rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,ef _ h.1,eg _ h.2]
      exact div_self ((ef _ h.1) ▸ Complex.exp_ne_zero _)
    · intro t ht
      rw [hs ht h]
      exact add_sub_cancel _ _
  obtain ⟨c,ec,hc⟩ := shift
  let F := fun t => if t ∈ A then f t else g t + c
  have hL (t) (ht : t ∈ A) : F t = f t := ite_eq_left ht
  have hR (t) (ht : t ∈ B) : F t = g t + c := by
    by_cases hm : t ∈ A
    · exact (hL t hm).trans (hc t ⟨hm,ht⟩).symm
    exact ite_eq_right hm
  refine ⟨F,(hf.congr hL).union_of_isClosed ((hg.add continuousOn_const).congr hR) ca cb,?_⟩
  rintro t (ht|ht)
  · rw [hL _ ht,ef _ ht]
  rw [hR _ ht,Complex.ofReal_add,add_mul,Complex.exp_add,eg _ ht,ec,mul_one]

private lemma exp_arg_unit {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (z.arg * Complex.I) = z := by
  simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

private lemma short_angle {p : ℝ → ℂ} {A : Set ℝ} (hc : ContinuousOn p A)
    (hn : ∀ t ∈ A, ‖p t‖ = 1) (hd : ∀ s ∈ A, ∀ t ∈ A, dist (p t) (p s) < 1) :
    HasAngle p A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨s,hs⟩
  · exact ⟨fun _ => 0,continuousOn_const,by simp⟩
  have hne : p s ≠ 0 := norm_ne_zero_iff.mp ((hn s hs).trans_ne one_ne_zero)
  let q := fun t => p t / p s
  have hm : MapsTo q A Complex.slitPlane := by
    intro t ht
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖p t / p s - 1‖ < 1
    rw [div_sub_one hne,norm_div,hn _ hs,div_one,← dist_eq_norm]
    exact hd _ hs _ ht
  have cq : ContinuousOn q A := hc.div_const _
  refine ⟨fun t => (q t).arg + (p s).arg,
    (Complex.continuousOn_arg.comp cq hm).add continuousOn_const,?_⟩
  intro t ht
  have hq : ‖q t‖ = 1 := by rw [show q t = p t / p s from rfl,norm_div,hn _ ht,hn _ hs,div_one]
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,exp_arg_unit hq,exp_arg_unit (hn _ hs)]
  exact div_mul_cancel₀ _ hne

theorem compact_lift {T : Set ℝ} (hk : IsCompact T) {p : ℝ → ℂ}
    (hc : ContinuousOn p T) (hn : ∀ t ∈ T, ‖p t‖ = 1) :
    ∃ f : ℝ → ℝ, ContinuousOn f T ∧ ∀ t ∈ T, Complex.exp (f t * Complex.I) = p t := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) 1 zero_lt_one
  obtain ⟨a,ha⟩ := hk.bddBelow
  obtain ⟨b,hb⟩ := hk.bddAbove
  let x := fun n : ℕ => a + n * (δ/2)
  have step (n : ℕ) : x (n+1) = x n + δ/2 := by
    simp only [x,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  have short {A : Set ℝ} (hA : A ⊆ T) {l : ℝ} (hl : A ⊆ Icc l (l + δ/2)) : HasAngle p A := by
    apply short_angle (hc.mono hA) (fun t ht => hn t (hA ht))
    intro s hs t ht
    apply hu _ (hA ht) _ (hA hs)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hl hs).1,(hl hs).2,(hl ht).1,(hl ht).2]
  have partialLift (n : ℕ) : HasAngle p (T ∩ Iic (x n)) := by
    induction n with
    | zero =>
      apply short inter_subset_left (l := a)
      intro t ht
      have he : x 0 = a := by simp [x]
      exact ⟨ha ht.1,(show t ≤ x 0 from ht.2).trans (by rw [he]; linarith)⟩
    | succ n ih =>
      have hpiece : HasAngle p (T ∩ Icc (x n) (x (n+1))) :=
        short inter_subset_left (l := x n) (by rw [step]; exact inter_subset_right)
      have eq : T ∩ Iic (x (n+1)) =
          (T ∩ Iic (x n)) ∪ (T ∩ Icc (x n) (x (n+1))) := by
        rw [← inter_union_distrib_left,Iic_union_Icc_eq_Iic (by rw [step]; linarith)]
      rw [eq]
      apply ih.join hpiece (hk.isClosed.inter isClosed_Iic) (hk.isClosed.inter isClosed_Icc)
      intro s hs t ht
      exact le_antisymm (le_trans hs.1.2 ht.2.2.1) (le_trans ht.1.2 hs.2.2.1)
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b - a) / (δ/2))
  have le : b ≤ x n := by
    unfold x
    linarith [(div_lt_iff₀ (half_pos hδ)).mp hn']
  have sub : T ⊆ Iic (x n) := fun _ ht => (hb ht).trans le
  simpa only [inter_eq_left.mpr sub,HasAngle] using partialLift n

end Quadrisecants.Face
