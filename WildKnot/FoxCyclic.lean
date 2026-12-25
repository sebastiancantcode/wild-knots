module

public import WildKnot.Fox

@[expose] public section

/-!
# The cyclic sheet permutation and the character of closed words

The sheet increment is the B exponent reduced modulo r. A word closing up on
a sheet therefore has B exponent r times an integer. The resulting character
on that sheet uses s(r) as the second multiplier.
-/

namespace WildKnot.Fox
open Pattern Letter
open scoped Fin.NatCast
noncomputable section

/-- Include all three B meridians, or all six P meridians. -/
def countLetter (b : Bool) : Letter → ℤ
  | pos a => if decide (6 ≤ a.val) = b then 1 else 0
  | neg a => if decide (6 ≤ a.val) = b then -1 else 0

def count (b : Bool) : Word → ℤ
  | [] => 0
  | l :: u => countLetter b l + count b u

theorem count_append (b : Bool) (u v : Word) :
    count b (u ++ v) = count b u + count b v := by
  induction u with
  | nil => simp [count]
  | cons l u ih => simp [count,ih,add_assoc]

/-- Exponents depend only on the presented group element. -/
theorem count_same (b : Bool) {u v : Word} (h : Same u v) :
    count b u = count b v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | append _ _ ih ik => rw [count_append,count_append,ih,ik]
  | cancel l =>
    cases l <;> simp only [count,countLetter,inverse] <;> split <;> norm_num
  | rel a => cases b <;> fin_cases a <;>
      norm_num [relator,outgoing,over,inverse,count,countLetter]

theorem multiplier_count (T S : Coeff) (l : Letter) :
    multiplier T S l = T ^ countLetter false l * S ^ countLetter true l := by
  cases l with
  | pos a | neg a =>
    by_cases h : a.val < 6
    · simp [countLetter,multiplier,h,not_le.mpr h]
    · simp [countLetter,multiplier,h,le_of_not_gt h]

theorem character_count {T S : Coeff} (hT : T ≠ 0) (hS : S ≠ 0) (u : Word) :
    character T S u = T ^ count false u * S ^ count true u := by
  induction u with
  | nil => simp [character,count]
  | cons l u ih =>
    rw [character,multiplier_count,ih,count,count,zpow_add₀ hT,zpow_add₀ hS]
    ring

variable {r : ℕ} [NeZero r]

def cyclic (r : ℕ) [NeZero r] : Equiv.Perm (Fin r) := Equiv.addRight 1

theorem step_cyclic (j : Fin r) (l : Letter) :
    step (cyclic r) j l = j + countLetter true l • (1 : Fin r) := by
  cases l with
  | pos a | neg a =>
    by_cases h : a.val < 6
    · simp [countLetter,step,h,not_le.mpr h]
    · simp [countLetter,step,cyclic,h,le_of_not_gt h]

theorem sheet_cyclic (j : Fin r) (u : Word) :
    sheet (cyclic r) j u = j + count true u • (1 : Fin r) := by
  induction u generalizing j with
  | nil => simp [count,sheet]
  | cons l u ih => rw [sheet,ih,step_cyclic,count,add_smul,add_assoc]

theorem closes (j : Fin r) (u : Word) :
    sheet (cyclic r) j u = j ↔ (r:ℤ) ∣ count true u := by
  rw [sheet_cyclic, add_eq_left]
  obtain ⟨k,h|h⟩ := (count true u).eq_nat_or_neg <;>
    simp [h,Fin.natCast_eq_zero,Int.natCast_dvd_natCast]

/-- The lifted graph is connected, already using the one edge b₀ on each sheet. -/
theorem connected (j k : Fin r) : ∃ u : Word, sheet (cyclic r) j u = k := by
  have h (n : ℕ) : count true (List.replicate n (pos 6)) = (n : ℤ) := by
    induction n with
    | zero => simp [count]
    | succ n ih => simp [List.replicate_succ,count,countLetter,ih,add_comm]
  refine ⟨List.replicate (k-j).val (pos 6),?_⟩
  rw [sheet_cyclic,h,natCast_zsmul,nsmul_one,Fin.cast_val_eq_self,add_sub_cancel]

/-- A closed word with multiplier S on every positive B edge has multiplier
S^r per unit of the normalized B exponent. -/
theorem closed_character {T S : Coeff} (hT : T ≠ 0) (hS : S ≠ 0) {j : Fin r} {u : Word}
    (hu : sheet (cyclic r) j u = j) :
    ∃ n : ℤ, count true u = (r : ℤ) * n ∧
      character T S u = T ^ count false u * (S ^ r) ^ n := by
  obtain ⟨n,hn⟩ := (closes j u).mp hu
  refine ⟨n,hn,?_⟩
  rw [character_count hT hS, hn, zpow_mul, zpow_natCast]

theorem pullback {j : Fin r} {u : Word} (hu : sheet (cyclic r) j u = j) :
    ∃ n : ℤ, count true u = (r : ℤ) * n ∧
      character t (s 1) u = t ^ count false u * s r ^ n ∧
      character t⁻¹ (s 1)⁻¹ u = t⁻¹ ^ count false u * (s r)⁻¹ ^ n := by
  obtain ⟨n,hn,h⟩ := closed_character t_ne (s_ne 1) hu
  have he : (s 1) ^ r = s r := by simp [s]
  refine ⟨n,hn,by rw [h,he],?_⟩
  rw [character_count (inv_ne_zero t_ne) (inv_ne_zero (s_ne 1)), hn, zpow_mul, zpow_natCast,
    inv_pow, he]

theorem cyclic_both (r : ℕ) [NeZero r] :
    Nontrivial (H₁ (cyclic r) t (s 1)) ∧ Nontrivial (H₁ (cyclic r) t⁻¹ (s 1)⁻¹) :=
  both _ (NeZero.pos r)

end
end WildKnot.Fox
