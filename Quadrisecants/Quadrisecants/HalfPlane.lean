import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Connected.TotallyDisconnected

open Set

namespace Quadrisecants.Slit

/-- For a path in the closed right half-plane, every continuous argument has
the same increments as the principal argument. The difference, multiplied by
`I`, takes its values in the discrete fiber of the exponential over `1`. -/
theorem halfplane {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (ht : ContinuousOn θ (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f t).re)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t * Complex.I) = f t / (‖f t‖ : ℂ)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      θ s - θ t = (f s).arg - (f t).arg := by
  have hn (t) (hx : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    intro hz
    have h := he t hx
    rw [hz, zero_div] at h
    exact Complex.exp_ne_zero _ h
  have hc : ContinuousOn (fun t => (f t).arg) (Icc (0 : ℝ) 1) := by
    refine Complex.continuousOn_arg.comp hf ?_
    intro t hx
    apply Complex.mem_slitPlane_iff.mpr
    rcases (hr t hx).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun him => hn t hx (Complex.ext h.symm him)
  let d := fun t => ((θ t - (f t).arg : ℝ) : ℂ) * Complex.I
  have hd : ContinuousOn d (Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (ht.sub hc)).mul continuousOn_const
  have hm : MapsTo d (Icc (0 : ℝ) 1) (Complex.exp ⁻¹' {1}) := by
    intro t hx
    have hne : (‖f t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hn t hx)
    have harg : Complex.exp ((f t).arg * Complex.I) = f t / (‖f t‖ : ℂ) :=
      (eq_div_iff hne).mpr ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I _))
    change Complex.exp (d t) = 1
    unfold d
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      harg, ← he t hx, div_self (Complex.exp_ne_zero _)]
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) :=
    ⟨(Complex.isCoveringMapOn_exp 1 (by simp)).discreteTopology_fiber⟩
  intro s hs t hx
  have h := isPreconnected_Icc.constant_of_mapsTo hdisc hd hm hs hx
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)

/-- A half-turn brings a path in the closed left half-plane into the right
half-plane and preserves all increments of the lifted angle. -/
theorem left_halfplane {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (ht : ContinuousOn θ (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (f t).re ≤ 0)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t * Complex.I) = f t / (‖f t‖ : ℂ)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      θ s - θ t = (-f s).arg - (-f t).arg := by
  have hr' (t) (hx : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (-f t).re := by
    rw [Complex.neg_re]
    exact neg_nonneg.mpr (hr t hx)
  have he' (t) (hx : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (((θ t + Real.pi : ℝ) : ℂ) * Complex.I) = -f t / (‖-f t‖ : ℂ) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      he t hx, mul_neg_one, norm_neg, neg_div]
  intro s hs t hx
  simpa only [add_sub_add_right_eq_sub] using
    halfplane (f := fun z => -f z) (θ := fun z => θ z + Real.pi)
      hf.neg (ht.add continuousOn_const) hr' he' s hs t hx

end Quadrisecants.Slit
