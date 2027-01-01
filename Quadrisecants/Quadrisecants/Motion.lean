import Quadrisecants.Realize
import Quadrisecants.Columns

/-!
# Uniform control in a conical chart

Use uniform continuity of the pair consisting of the physical point and
the chart direction. At the vertex the physical points coincide, so no
comparison of their angular coordinates is needed.
-/

namespace Quadrisecants.Motion

open Realize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_motion {φ : Coord → Coord → E}
    (hφ : Continuous (Function.uncurry φ)) (hu : ∀ x y, ‖φ x y‖ = 1)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (b : Base R) (y z : Coord),
      (0 < (b.2 : ℝ) → |(z : ℝ) - y| ≤ ε) →
      dist ((b.2 : ℝ) • φ b.1 y) ((b.2 : ℝ) • φ b.1 z) ≤ δ ∧
      dist (Columns.direction ((b.2 : ℝ) • φ b.1 y))
        (Columns.direction ((b.2 : ℝ) • φ b.1 z)) ≤ δ := by
  let u := fun p : Base R × Coord => φ p.1.1 p.2
  have cu : Continuous u := hφ.comp (continuous_fst.fst.prodMk continuous_snd)
  let F := fun p : Base R × Coord => ((p.1.2 : ℝ) • u p, u p)
  have cF : Continuous F := (continuous_fst.snd.subtype_val.smul cu).prodMk cu
  obtain ⟨η,hη,hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cF) δ hδ
  refine ⟨η / 2,half_pos hη,?_⟩
  intro b y z h
  rcases b.2.property.1.eq_or_lt with h0 | hr
  · simp [h0.symm,hδ.le]
  have hd : dist (b,y) (b,z) < η := by
    rw [Prod.dist_eq]
    change max (dist b b) (dist (y : ℝ) (z : ℝ)) < η
    rw [dist_self,dist_comm (y : ℝ),Real.dist_eq]
    exact max_lt hη ((h hr).trans_lt (half_lt_self hη))
  have hm := (hsmall hd).le
  rw [Prod.dist_eq,max_le_iff] at hm
  have dir (w : Coord) : Columns.direction ((b.2 : ℝ) • φ b.1 w) = φ b.1 w := by
    rw [Columns.direction,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
      inv_smul_smul₀ hr.ne']
  rw [dir,dir]
  exact hm

end Quadrisecants.Motion
