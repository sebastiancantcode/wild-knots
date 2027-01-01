import Quadrisecants.ScalarDescent
import Quadrisecants.UniversalDescent

/-!
# Local images controlled by affine descent

One free presentation and a family of scalar tests with parallel
origins suffice. The rank conditions refer only to the original
scalar periods and can be checked before constructing any lifts.
-/

namespace Quadrisecants.Trace.BasedFrame
open Set Rank Projective SupportDrop
noncomputable section

variable {Y X ι H J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyPathConnectedSpace Y]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U) [Group H]
  (φ : FundamentalGroup Y o →* H) {f : X → Y}

local notation "G" => FundamentalGroup Y o
local notation "R" => MonoidAlgebra ℚ H
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "τ" => (1 : G →* ℚ)

def Conclusion (φ : G →* H) (B : Subgroup G) (l : J → PG τ →ₗ[ℚ] ℚ) : Prop :=
  (Module.rank ℚ (LinearMap.pi l).ker = 0 → B.map φ = ⊥) ∧
    (Module.rank ℚ (LinearMap.pi l).ker ≤ 1 →
      ∀ height : H →* Multiplicative ℤ, (∃ a ∈ B, (height (φ a)).toAdd = 1) →
        Function.Bijective (height.comp (B.map φ).subtype))

theorem images (hi : LocallyIndicable H) {W : Set Y} (op : IsOpen W) (h : o ∈ W)
    (l : J → PG τ →ₗ[ℚ] ℚ)
    (A : F.Presentation ρ f) (pa : Descends A)
    (T : ∀ j, F.Scalar φ f (fun g => l j (d τ g)))
    (pt : ∀ j, Descends (T j)) (sec : ∀ j, Nonempty ((T j).Trivial W)) :
    Conclusion φ (loopImage h) l := by
  have hl : LiftsModuloPrincipal ρ := (projective_iff_lifts ρ).mp (F.projective ρ (A := A) pa)
  have lift (j : J) : ∃ z : G → R, ∃ hz : Crossed ρ z,
      (∃ n : R, ∀ a ∈ loopImage h, z a = principal ρ n a) ∧
      augmentedForm (ε).toRingHom (augmentation_action φ) hz = l j := by
    have hc := (crossed_d τ).map (l j)
    obtain ⟨z,hz,e,s⟩ := F.lift_scalar φ hc (A := T j) (pt j)
    refine ⟨z,hz,s W op h (sec j),?_⟩
    rw [form_eq φ hc hz e]
    exact hom_ext fun g => desc_d _ _ g
  choose z hz hs he using lift
  have eq := funext he
  constructor
  · intro hr
    exact endpoint_image hi φ hl (loopImage h) z hz hs (by rw [eq]; exact hr)
  · intro hr height ha
    exact LocalImage.cyclic_image hi φ height hl (loopImage h) z hz hs (by rw [eq]; exact hr) ha

end
end Quadrisecants.Trace.BasedFrame
