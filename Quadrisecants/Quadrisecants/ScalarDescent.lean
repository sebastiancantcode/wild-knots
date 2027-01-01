import Quadrisecants.FrameDescent
import Quadrisecants.CyclicImage

/-! A lifted scalar period is principal on the image of each smaller
open set with a section upstairs. Its augmentation is exactly the
original period on the whole fundamental group. -/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective Rank SupportDrop
noncomputable section

variable {Y X ι H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U) [Group H]
  (φ : FundamentalGroup Y o →* H) {f : X → Y}

local notation "G" => FundamentalGroup Y o
local notation "R" => MonoidAlgebra ℚ H
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)

abbrev Scalar (f : X → Y) (u : G → ℚ) :=
  Atlas f U (F.linear ρ R) (ε).toLinearMap (F.offset u)

variable [LocallyPathConnectedSpace Y]

theorem lift_scalar {u : G → ℚ} (hu : Crossed (1 : G →* ℚ) u)
    {A : F.Scalar φ f u} (ha : Descends A) :
    ∃ z : G → R, Crossed ρ z ∧ (∀ g, ε (z g) = u g) ∧
      ∀ W : Set Y, IsOpen W → ∀ h : o ∈ W, Nonempty (A.Trivial W) →
        ∃ n : R, ∀ g ∈ loopImage h, z g = principal ρ n g := by
  let _ : Module R ℚ := Module.compHom ℚ (ε).toRingHom
  let q : R →ₗ[R] ℚ :=
    { (ε).toLinearMap.toAddMonoidHom with
      map_smul' := fun r x => show ε (r*x) = ε r * ε x from map_mul ε r x }
  have hc : Crossed ρ u := by
    intro g r
    change u (g*r) = u g + (ε).toRingHom (ρ g) * u r
    rw [augmentation_action φ, one_mul, hu, MonoidHom.one_apply, one_smul]
  exact F.of_descent ρ q hc (A := A) ha

omit [LocallyPathConnectedSpace Y] in
theorem form_eq {u : G → ℚ} (hu : Crossed (1 : G →* ℚ) u)
    {z : G → R} (hz : Crossed ρ z) (e : ∀ g, ε (z g) = u g) :
    augmentedForm (ε).toRingHom (augmentation_action φ) hz = desc u hu := by
  refine hom_ext fun g => ?_
  rw [augmentedForm,desc_d,desc_d]
  exact e g

end
end Quadrisecants.Trace.BasedFrame
