import Quadrisecants.EndCollarBall
import Quadrisecants.BeltSphere
import Quadrisecants.FirstExit

/-! Each spherical rim becomes a plane upon removal of its attachment.
The point need not be one of the two poles. -/

namespace Quadrisecants.EndCollar.CutBall
open Set Metric Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K : Set Y} (B : CutBall K)

def rimSphere : B.rim ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let chart : sphere (0 : ℂ × ℝ) B.r ≃ₜ B.rim :=
    B.e.homeomorphOfImageSubsetSource (sphere_subset_closedBall.trans B.src) rfl
  let scale : Belt.S ≃ₜ sphere (0 : ℂ × ℝ) B.r :=
    (Homeomorph.smulOfNeZero B.r B.pos.ne').subtype (by
      intro z
      change z ∈ sphere (0 : ℂ × ℝ) 1 ↔ B.r • z ∈ sphere (0 : ℂ × ℝ) B.r
      rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
        abs_of_pos B.pos,mul_eq_left₀ B.pos.ne'])
  exact (chart.symm.trans scale.symm).trans Belt.sphereEquiv

theorem puncture (x : Y) (hx : x ∈ B.rim) : Nonempty (↥(B.rim \ {x}) ≃ₜ ℂ) := by
  let o : B.rim := ⟨x,hx⟩
  let T := (Subtype.val : B.rim → Y) ⁻¹' ({x}ᶜ : Set Y)
  let a : ↥T ≃ₜ ↥(B.rim \ {x}) :=
    (IsEmbedding.subtypeVal.homeomorphImage T).trans
      (Homeomorph.setCongr (Subtype.image_preimage_coe B.rim {x}ᶜ))
  let b : ↥T ≃ₜ ↥({B.rimSphere o}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    B.rimSphere.subtype (by
      intro y
      change y.val ≠ x ↔ B.rimSphere y ≠ B.rimSphere o
      exact not_congr ⟨fun h => congrArg B.rimSphere (Subtype.ext h),
        fun h => congrArg Subtype.val (B.rimSphere.injective h)⟩)
  obtain ⟨c⟩ := Face.sphere_puncture finrank_euclideanSpace_fin (B.rimSphere o)
  exact ⟨a.symm.trans (b.trans c)⟩

end
end Quadrisecants.EndCollar.CutBall
