module

public import WildKnot.Obstruction
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Coordinates for stereographic projection. -/

namespace WildKnot.EuclideanKnot
open Set Topology TauCeti
noncomputable section

/-- Real and imaginary parts of the complex coordinate, followed by the height. -/
def coordinates : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.re,p.1.im,p.2]
  invFun x := ((x 0 : ℂ) + x 1 * Complex.I,x 2)
  left_inv := by
    intro p
    exact Prod.ext (Complex.re_add_im _) rfl
  right_inv := by
    intro x
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by fun_prop

end
end WildKnot.EuclideanKnot
