import Quadrisecants.Families
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact components in disjoint parameter annuli

Each component uses a compact set of parameters avoiding the centre. After
choosing it, place the next radius below all of its absolute parameter values.
-/

namespace Quadrisecants.Families

open Set Filter EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

theorem annuli_with (P : Set (ℝ × ℝ) → Prop) (hB : 0 < B)
    (h : ∀ b : ℝ, 0 < b → ∃ C ∈ compacts γ B, P C ∧ used C ⊆ domain b) :
    ∃ (r : ℕ → ℝ) (C : ℕ → Set (ℝ × ℝ)),
      r 0 = B ∧ Function.Injective C ∧ Tendsto r atTop (nhds 0) ∧
      ∀ n : ℕ, 0 < r (n+1) ∧ r (n+1) < r n / 2 ∧ C n ∈ compacts γ B ∧ P (C n) ∧
        ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n := by
  have step (b : Ioi (0 : ℝ)) :
      ∃ (c : Ioi (0 : ℝ)) (D : Set (ℝ × ℝ)), (c : ℝ) < (b : ℝ) / 2 ∧
        D ∈ compacts γ B ∧ P D ∧ ∀ x ∈ used D, (c : ℝ) < |x| ∧ |x| < (b : ℝ) := by
    obtain ⟨D, hD, hpD, hsub⟩ := h b b.2
    have hk : IsCompact (used D) :=
      (hD.2.image continuous_fst).union (hD.2.image continuous_snd)
    obtain ⟨p, hp⟩ := (component_connected hD.1).1
    obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn ⟨p.1, .inl (mem_image_of_mem _ hp)⟩
      continuous_abs.continuousOn
    have hy' : 0 < |y| := abs_pos.mpr (hsub hy).2
    obtain ⟨c, hc, hlt⟩ := exists_between (lt_min (half_pos b.2) hy')
    obtain ⟨hcb, hcy⟩ := lt_min_iff.mp hlt
    exact ⟨⟨c,hc⟩, D, hcb, hD, hpD, fun x hx ↦
      ⟨hcy.trans_le (hmin hx), abs_lt.mpr (hsub hx).1⟩⟩
  choose next D hlt hD hP hused using step
  let s : ℕ → Ioi (0 : ℝ) := Nat.rec ⟨B,hB⟩ fun _ b ↦ next b
  let r : ℕ → ℝ := fun n ↦ (s n).val
  let C := fun n ↦ D (s n)
  have hp (n) : 0 < r n := (s n).2
  have half (n) : r (n+1) < r n / 2 := hlt (s n)
  have shell (n) : ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n := hused (s n)
  refine ⟨r, C, rfl, ?_, ?_, fun n ↦ ⟨hp (n+1), half n, hD (s n), hP (s n), shell n⟩⟩
  · have dec : StrictAnti r :=
      strictAnti_nat_of_succ_lt fun n ↦ (half n).trans (half_lt_self (hp n))
    have diff {i j : ℕ} (hij : i < j) : C i ≠ C j := by
      intro he
      obtain ⟨p, hp'⟩ := (component_connected (hD (s i)).1).1
      have hx : p.1 ∈ used (C i) := .inl (mem_image_of_mem _ hp')
      exact (shell i _ hx).1.not_ge
        ((shell j _ (he ▸ hx)).2.le.trans (dec.antitone (Nat.succ_le_of_lt hij)))
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji ↦ diff hji he.symm)
      (le_of_not_gt fun hij ↦ diff hij he)
  · have ht : Tendsto (fun n : ℕ ↦ B * (1/2 : ℝ)^n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).const_mul B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ (hp n).le) ?_
    intro n
    change r n ≤ B * (1/2 : ℝ)^n
    induction n with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact (half n).le.trans (div_le_div_of_nonneg_right ih zero_le_two)

theorem annuli (hB : 0 < B)
    (h : ∀ b : ℝ, 0 < b → ∃ C ∈ compacts γ B, used C ⊆ domain b) :
    ∃ (r : ℕ → ℝ) (C : ℕ → Set (ℝ × ℝ)),
      r 0 = B ∧ Function.Injective C ∧ Tendsto r atTop (nhds 0) ∧
      ∀ n : ℕ, 0 < r (n+1) ∧ r (n+1) < r n / 2 ∧ C n ∈ compacts γ B ∧
        ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n := by
  simpa only [true_and] using annuli_with (γ := γ) (fun _ => True) hB
    (fun b hb => by simpa only [true_and] using h b hb)

end Quadrisecants.Families
