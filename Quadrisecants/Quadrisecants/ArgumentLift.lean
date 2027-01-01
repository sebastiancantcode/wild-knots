import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

open Set

namespace Quadrisecants.Slit

/-- A nonvanishing continuous function on the closed square has a continuous real
argument. Lift the function itself through the exponential, then take imaginary parts. -/
theorem lift_argument {f : ℝ × ℝ → ℂ}
    (hc : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f x ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, ContinuousOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        Complex.exp (θ x * Complex.I) = f x / (‖f x‖ : ℂ) := by
  classical
  let D := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let x₀ : D := ⟨(0, 0), by simp [D]⟩
  have hD : Convex ℝ D := (convex_Icc _ _).prod (convex_Icc _ _)
  have := hD.contractibleSpace ⟨_, x₀.2⟩
  have := hD.locallyPathConnectedSpace
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨D.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hc⟩
    (a₀ := x₀) (Complex.exp_log (hn x₀ x₀.2)) (fun x ↦ hn x x.2)
  let θ := fun x ↦ if h : x ∈ D then (g ⟨x, h⟩).im else 0
  have hθ (x) (hx : x ∈ D) : θ x = (g ⟨x, hx⟩).im := by simp [θ, hx]
  refine ⟨θ, ?_, ?_⟩
  · have heq : D.domRestrict θ = Complex.im ∘ g := funext fun x ↦ hθ x x.2
    exact continuousOn_iff_continuous_domRestrict.mpr
      (heq.symm ▸ (Complex.continuous_im.comp g.continuous))
  · intro x hx
    have hxg : Complex.exp (g ⟨x, hx⟩) = f x := congrFun hg ⟨x, hx⟩
    rw [hθ x hx, ← hxg, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    exact congrArg Complex.exp (eq_sub_iff_add_eq'.mpr (Complex.re_add_im _))

end Quadrisecants.Slit
