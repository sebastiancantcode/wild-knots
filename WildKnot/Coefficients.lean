module

public import WildKnot.Completion
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two Laurent multipliers and the uniform gain from twisting -/

open HahnSeries

namespace WildKnot

noncomputable section

/-- The series variable. -/
def h : Coeff := single 1 1
def t : Coeff := 1 + h
def s (r : ℕ) : Coeff := (1 - t⁻¹) ^ r

theorem h_ne : h ≠ 0 := single_ne_zero one_ne_zero
theorem h_order : h.order = 1 := order_single one_ne_zero

theorem t_coeff : t.coeff 0 = 1 := by
  simp [t, h]

theorem t_ne : t ≠ 0 := by
  intro ht
  simpa [ht] using t_coeff

theorem t_order : t.order = 0 := by
  apply le_antisymm
  · exact order_le_of_coeff_ne_zero (by rw [t_coeff]; exact one_ne_zero)
  · have h₁ := min_order_le_order_add (x := (1 : Coeff)) (y := h) t_ne
    simpa [t, h_order] using h₁

theorem t_inv_order : t⁻¹.order = 0 := by
  have e := order_mul t_ne (inv_ne_zero t_ne)
  simpa [mul_inv_cancel₀ t_ne, t_order] using e.symm

theorem s_one_eq : s 1 = h * t⁻¹ := by
  rw [s, pow_one, show h = t - 1 by simp [t], sub_mul, mul_inv_cancel₀ t_ne, one_mul]

theorem s_ne (r : ℕ) : s r ≠ 0 := by
  have ha : s 1 ≠ 0 := by rw [s_one_eq]; exact mul_ne_zero h_ne (inv_ne_zero t_ne)
  unfold s at ha ⊢
  rw [pow_one] at ha
  exact pow_ne_zero _ ha

theorem s_order (r : ℕ) : (s r).order = (r : ℤ) := by
  have eq : s r = (s 1) ^ r := by simp [s]
  rw [eq, order_pow, s_one_eq, order_mul h_ne (inv_ne_zero t_ne), h_order, t_inv_order]
  simp

private theorem high_add {x y : Coeff}
    (hx : x ≠ 0 → 1 ≤ x.order) (hy : y ≠ 0 → 1 ≤ y.order)
    (hn : x + y ≠ 0) : 1 ≤ (x + y).order := by
  by_cases h₁ : x = 0
  · subst x
    rw [zero_add] at hn ⊢
    exact hy hn
  by_cases h₂ : y = 0
  · subst y
    rw [add_zero] at hn ⊢
    exact hx hn
  exact le_trans (le_min (hx h₁) (hy h₂)) (min_order_le_order_add hn)

theorem pow_gain (n : ℕ) (hn : t ^ n - 1 ≠ 0) : 1 ≤ (t ^ n - 1).order := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    have e : t ^ (n+1) - 1 = t ^ n * h + (t ^ n - 1) := by
      rw [pow_succ]; unfold t; ring
    rw [e] at hn ⊢
    refine high_add (fun _ => ?_) ih hn
    rw [order_mul (pow_ne_zero n t_ne) h_ne, order_pow, h_order, t_order]
    simp

/-- This bound is independent of the integer exponent and includes negative transports.
For zero series the weight cutoff holds at all levels. -/
theorem twist_gain (k : ℤ) (hk : t ^ k - 1 ≠ 0) : 1 ≤ (t ^ k - 1).order := by
  obtain ⟨n,rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast] at hk ⊢
    exact pow_gain n hk
  · have e : t ^ (-(n : ℤ)) - 1 = -(t ^ n - 1) * (t⁻¹) ^ n := by
      rw [zpow_neg, zpow_natCast, inv_pow, neg_mul, sub_mul,
        mul_inv_cancel₀ (pow_ne_zero n t_ne), one_mul, neg_sub]
    rw [e] at hk ⊢
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hk
    rw [order_mul hl hr, order_neg, order_pow, t_inv_order, smul_zero, add_zero]
    exact pow_gain n (neg_ne_zero.mp hl)

end
end WildKnot
