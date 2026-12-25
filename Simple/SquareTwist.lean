module

public import Simple.Lifting
public import WildKnot.Deck

@[expose] public section
/-!
# The meridional coefficient

Here the monomial of exponent one is q, the variable named h in
WildKnot.Coefficients. The meridian acts by (1 − q²)⁻¹. Changing a face
transport by any integer power of this unit leaves it unchanged modulo q².
-/

open HahnSeries TauCeti
namespace WildKnot.Chains.Lifting
noncomputable section

def meridian : Coeff := (1 - h^2)⁻¹

private theorem den_coeff : (1 - h^2).coeff 0 = 1 := by
  simp [h,sq]

private theorem den_ne : (1 - h^2) ≠ 0 := by
  intro he
  simpa [he] using den_coeff

private theorem den_order : (1 - h^2).order = 0 := by
  apply le_antisymm
  · exact order_le_of_coeff_ne_zero (by rw [den_coeff]; exact one_ne_zero)
  · rw [sub_eq_add_neg]
    have h₁ : 1 + -(h^2) ≠ 0 := by simpa only [sub_eq_add_neg] using den_ne
    exact le_trans (by simp [order_neg,order_pow,h_order]) (min_order_le_order_add h₁)

theorem meridian_ne : meridian ≠ 0 := inv_ne_zero den_ne

theorem meridian_order : meridian.order = 0 := by
  have h₁ := order_mul den_ne meridian_ne
  simpa [meridian,mul_inv_cancel₀ den_ne,den_order] using h₁.symm

private theorem gain_add {x y : Coeff}
    (hx : x ≠ 0 → 2 ≤ x.order) (hy : y ≠ 0 → 2 ≤ y.order)
    (hn : x + y ≠ 0) : 2 ≤ (x + y).order := by
  by_cases h₁ : x = 0
  · subst x
    rw [zero_add] at hn ⊢
    exact hy hn
  by_cases h₂ : y = 0
  · subst y
    rw [add_zero] at hn ⊢
    exact hx hn
  exact le_trans (le_min (hx h₁) (hy h₂)) (min_order_le_order_add hn)

private theorem den_gain (n : ℕ) (hn : (1 - h^2)^n - 1 ≠ 0) :
    2 ≤ ((1 - h^2)^n - 1).order := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    have e : (1-h^2)^(n+1) - 1 = -((1-h^2)^n * h^2) + ((1-h^2)^n - 1) := by
      rw [pow_succ]; ring
    rw [e] at hn ⊢
    refine gain_add (fun _ => ?_) ih hn
    rw [order_neg,order_mul (pow_ne_zero n den_ne) (pow_ne_zero 2 h_ne),order_pow,order_pow]
    simp [h_order,den_order]

theorem meridian_gain (k : ℤ) (hk : meridian^k - 1 ≠ 0) :
    2 ≤ (meridian^k - 1).order := by
  obtain ⟨n,rfl | rfl⟩ := k.eq_nat_or_neg
  · have e : meridian ^ (n : ℤ) - 1 = -((1-h^2)^n - 1) * meridian^n := by
      rw [zpow_natCast, meridian, inv_pow, neg_mul, sub_mul,
        mul_inv_cancel₀ (pow_ne_zero n den_ne), one_mul, neg_sub]
    rw [e] at hk ⊢
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hk
    rw [order_mul hl hr,order_neg,order_pow,meridian_order,smul_zero,add_zero]
    exact den_gain n (neg_ne_zero.mp hl)
  · rw [zpow_neg,zpow_natCast,meridian,← inv_pow,inv_inv] at hk ⊢
    exact den_gain n hk

variable {ι κ ν : Type*} {w : ι → ℝ} {v : κ → ℝ} {u : ν → ℝ}
    (d : Operator w v 0) (k : ι → κ → ℤ)

/-- Twist by the meridional transports from the path frames. -/
def twist : Operator w v 0 where
  entry i j := d.entry i j * meridian ^ k i j
  finite i := (d.finite i).subset fun j hj => left_ne_zero_of_mul hj
  bound i j hn := by
    obtain ⟨he,hk⟩ := mul_ne_zero_iff.mp hn
    rw [order_mul he hk,Deck.zorder meridian_ne,meridian_order,mul_zero,add_zero]
    simpa using d.bound i j he

private def difference : Operator w v 2 where
  entry i j := d.entry i j - (twist d k).entry i j
  finite i := (d.finite i).subset (by
    intro j hj he
    exact hj (by simp [twist, he]))
  bound i j hn := by
    have e : d.entry i j - (twist d k).entry i j =
        -(d.entry i j * (meridian ^ k i j - 1)) := by
      simp [twist, mul_sub]
    rw [e, neg_ne_zero] at hn
    obtain ⟨he,hk⟩ := mul_ne_zero_iff.mp hn
    have ht : (2 : ℝ) ≤ ((meridian ^ k i j - 1).order : ℝ) := by
      exact_mod_cast meridian_gain _ hk
    rw [e, order_neg, order_mul he hk, Int.cast_add]
    linarith [d.bound _ _ he]

theorem agree_twist : Agree d (twist d k) := by
  have h : (difference d k).act = d.act - (twist d k).act := by
    apply NovikovModule.lhom_ext (difference d k).continuous_act
      (d.continuous_act.sub (twist d k).continuous_act)
    intro p
    apply Subtype.ext
    funext q
    simp only [Operator.act,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,
      NovikovModule.kernelMap_ofFinsupp_single_val,Operator.matrix,difference,mul_sub,coeff_sub]
  rintro x ⟨a,ha,hx⟩
  have h₂ := (difference d k).shift a x hx
  rw [h,LinearMap.sub_apply] at h₂
  exact ⟨a + 2,by linarith,h₂⟩

/-- The finite ordinary lifting condition suffices for vanishing of the twisted
completed homology in the chosen degree. -/
theorem exact_twist (B : Operator v u 0) (l : κ → ν → ℤ) (hs : OneStep d B)
    (sq : ∀ p, (twist B l).linear ((twist d k).linear p) = 0) :
    Function.Exact (twist d k).linear (twist B l).linear :=
  hs.exact (agree_twist d k) (agree_twist B l) sq

end
end WildKnot.Chains.Lifting
