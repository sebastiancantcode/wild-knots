module

public import WildKnot.SubcomplexSupport

@[expose] public section

/-!
# A uniform bound for a finite exterior readout

The loss can be taken to be any upper bound for the finitely many differences
between a simplex weight and the order of an entry of the readout matrix.
-/

namespace WildKnot.Chains
open HahnSeries

theorem order_sum {ι : Type*} (S : Finset ι) (x : ι → Coeff) (a : ℝ)
    (h : ∀ i ∈ S, x i ≠ 0 → a ≤ ((x i).order : ℝ)) :
    (∑ i ∈ S, x i) ≠ 0 → a ≤ (((∑ i ∈ S, x i)).order : ℝ) := by
  refine Finset.sum_induction x (fun y => y ≠ 0 → a ≤ (y.order : ℝ)) ?_
    (fun hz => (hz rfl).elim) h
  intro y z hy hz hn
  by_cases he : y = 0
  · rw [he, zero_add] at hn ⊢
    exact hz hn
  by_cases he' : z = 0
  · rw [he', add_zero] at hn ⊢
    exact hy hn
  have hu : (min y.order z.order : ℤ) ≤ (y+z).order := min_order_le_order_add hn
  apply le_trans _ (Int.cast_le (R := ℝ) |>.mpr hu)
  rw [Int.cast_min]
  exact le_min (hy he) (hz he')

theorem finite_bound {E : Type*} [Finite E] {m : ℕ} (w : E → ℝ)
    (R : (E → Coeff) →ₗ[Coeff] Vec m) :
    ∃ loss : ℝ, ∀ x a, (∀ i, x i ≠ 0 → a ≤ w i + ((x i : Coeff).order : ℝ)) →
      ∀ j, R x j ≠ 0 → a - loss ≤ ((R x j).order : ℝ) := by
  classical
  let := Fintype.ofFinite E
  let b (i : E) : E → Coeff := Pi.single i 1
  let diff (p : E × Fin m) : ℝ := w p.1 - ((R (b p.1) p.2).order : ℝ)
  obtain ⟨c,hc⟩ := (Set.finite_range diff).bddAbove
  refine ⟨c,fun x a hx j => ?_⟩
  have e : R x j = ∑ i : E, x i * R (b i) j := by
    have he : x = ∑ i : E, x i • b i := by
      funext i
      simp [b,Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [he, map_sum]
    simp [Finset.sum_apply]
  rw [e]
  apply order_sum
  intro i _ hi
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  rw [order_mul h₁ h₂, Int.cast_add]
  have hl : w i - ((R (b i) j).order : ℝ) ≤ c := hc (Set.mem_range_self (i,j))
  linarith [hx i h₁]

theorem read_bound {ι : Type*} {w : ι → ℝ} {E : Set ι} {m : ℕ}
    (hE : E.Finite) (R : supported w E →ₗ[Coeff] Vec m) :
    ∃ loss : ℝ, ∀ (p : Expanded w) (a : ℝ), p ∈ filtration w a → ∀ i,
      R (keep w E ((coordinates w).symm p)) i ≠ 0 →
        a - loss ≤ ((R (keep w E ((coordinates w).symm p)) i).order : ℝ) := by
  let : Fintype E := hE.fintype
  let B := finiteEquiv w E hE
  obtain ⟨c,hc⟩ := finite_bound (fun i : E => w i.val) (R.comp B.symm.toLinearMap)
  refine ⟨c,fun p a hp => ?_⟩
  let x := (coordinates w).symm p
  have h : coordinates w x ∈ filtration w a := by simpa [x]
  have hw : ∀ i : E, B (keep w E x) i ≠ 0 →
      a ≤ w i.val + ((B (keep w E x) i).order : ℝ) := by
    intro i
    change E.indicator x.val i.val ≠ 0 → a ≤ w i.val + ((E.indicator x.val i.val).order : ℝ)
    rw [Set.indicator_of_mem i.property]
    exact (mem_filtration_iff w x a).mp h _
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    using hc (B (keep w E x)) a hw

end WildKnot.Chains
