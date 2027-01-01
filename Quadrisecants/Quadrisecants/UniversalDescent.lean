import Quadrisecants.FrameDescent

/-!
# Projectivity from one affine atlas

Use the free presentation as the coefficient surjection and the
universal generator as the prescribed crossed map. This one lifting
problem provides a linear section of the quotient.
-/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective
noncomputable section
variable {Y X ι R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  [Ring R] [Algebra ℚ R] (ρ : FundamentalGroup Y o →* R)
  {f : X → Y}

abbrev Presentation (f : X → Y) :=
  F.Above ρ (relations ρ).mkQ f (d ρ)

variable [LocallyPathConnectedSpace Y]

theorem lift_universal {A : F.Presentation ρ f} (ha : Descends A) :
    ∃ z : FundamentalGroup Y o → FundamentalGroup Y o →₀ R,
      Crossed ρ z ∧ (∀ g, (relations ρ).mkQ (z g) = d ρ g) ∧
      ∀ W : Set Y, IsOpen W → ∀ h : o ∈ W, Nonempty (A.Trivial W) →
        ∃ n, ∀ g ∈ loopImage h, z g = principal ρ n g := by
  exact F.of_descent ρ (relations ρ).mkQ (crossed_d ρ) (A := A) ha

theorem projective {A : F.Presentation ρ f} (ha : Descends A) :
    Module.Projective R (PG ρ) := by
  obtain ⟨z,hz,eq,_⟩ := F.lift_universal ρ ha
  exact one_lift z hz eq

theorem projective_of_cuts [T2Space X] (A : F.Presentation ρ f) (hf : IsProperMap f)
    (D : LocalIndex f) {r s : X → ℝ} (cr : Continuous r) (cs : Continuous s)
    (nc : ∀ y, Fiber.NoCorner (f ⁻¹' {y}) r s) :
    Module.Projective R (PG ρ) := by
  exact F.projective ρ (A := A) (F.descent_of_cuts ρ (relations ρ).mkQ A hf D cr cs nc)

end
end Quadrisecants.Trace.BasedFrame
