module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving a point of the three-sphere to a fixed pole

In coordinates on the real unit sphere, left multiplication by the
conjugate of a unit quaternion moves that point to the pole. The norm
identity gives injectivity, and the formulas give joint continuity.
-/

namespace WildKnot.SphereMove
noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => (Metric.sphere (0 : E) 1)

private theorem normSq (x : E) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The point with real coordinate one. -/
def north : S := ⟨!₂[1,0,0,0], by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, normSq]
  simp⟩

/-- Coordinates of the quaternion product of the conjugate of `p` with `x`. -/
def product (p x : E) : E :=
  !₂[p 0*x 0 + p 1*x 1 + p 2*x 2 + p 3*x 3,
     p 0*x 1 - p 1*x 0 - p 2*x 3 + p 3*x 2,
     p 0*x 2 + p 1*x 3 - p 2*x 0 - p 3*x 1,
     p 0*x 3 - p 1*x 2 + p 2*x 1 - p 3*x 0]

private theorem norm_product (p : S) (x : E) : ‖product p.val x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  calc
    _ = ‖p.val‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [normSq, normSq, normSq]
      simp [product]
      ring
    _ = _ := by rw [mem_sphere_zero_iff_norm.mp p.property, one_pow, one_mul]

/-- Apply the isometry determined by the moving pole. -/
def move (p x : S) : S := ⟨product p.val x.val, by
  rw [mem_sphere_zero_iff_norm, norm_product, mem_sphere_zero_iff_norm.mp x.property]⟩

@[simp] theorem move_north (x : S) : move north x = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [move, north, product]

@[simp] theorem move_self (p : S) : move p p = north := by
  have h := normSq p.val
  rw [mem_sphere_zero_iff_norm.mp p.property, one_pow] at h
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [move, north, product]
  · simpa only [sq] using h.symm
  all_goals ring

theorem move_injective (p : S) : Function.Injective (move p) := by
  intro x y e
  have h : product p.val (x.val - y.val) = product p.val x.val - product p.val y.val := by
    ext i
    fin_cases i <;> simp [product] <;> ring
  have he : product p.val x.val = product p.val y.val := congrArg Subtype.val e
  apply Subtype.ext
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_product p, h, he, sub_self, norm_zero]

theorem continuous_move : Continuous (fun x : S × S => move x.1 x.2) := by
  unfold move product
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

end
end WildKnot.SphereMove
