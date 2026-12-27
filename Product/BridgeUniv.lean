module

public import Product.Bridge
public import WildKnot.GraphPartIncl

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# All supported labels give the full punctured complex

The ambient chain complex uses all chains. The supported version for
any family containing every label is canonically isomorphic to it,
compatibly with inclusion from any smaller family.
-/

namespace WildKnot.ProductTrack
open Chains
noncomputable section
/-- All narrow chains of the track complement. -/
abbrev punctured {η : ℝ} (L : Data (WZ := WZ) η) (r : ℕ) := (skeleton L.full r).relative

variable {η : ℝ} {r : ℕ} {L : Data (WZ := WZ) η}
  {P : (skeleton L.full r).cells.Part}
  (h₂ : ∀ i, i ∈ P.S₂) (h₁ : ∀ i, i ∈ P.S₁) (h₀ : ∀ i, i ∈ P.S₀)

def intoPunctured (Q : (skeleton L.full r).cells.Part) :
    MV.Map Q.complex (punctured L r) where
  f₂ := (supported _ Q.S₂).subtype
  f₁ := (supported _ Q.S₁).subtype
  f₀ := (supported _ Q.S₀).subtype
  comm₂ _ := rfl
  comm₁ _ := rfl

def fromPunctured : MV.Map (punctured L r) P.complex where
  f₂ := LinearMap.id.codRestrict (supported _ P.S₂) (fun _ i hi => (hi (h₂ i)).elim)
  f₁ := LinearMap.id.codRestrict (supported _ P.S₁) (fun _ i hi => (hi (h₁ i)).elim)
  f₀ := LinearMap.id.codRestrict (supported _ P.S₀) (fun _ i hi => (hi (h₀ i)).elim)
  comm₂ _ := rfl
  comm₁ _ := rfl

def univEquiv : (punctured L r).H₁ ≃ₗ[Coeff] P.H₁ where
  toLinearMap := (fromPunctured h₂ h₁ h₀).induced
  invFun := (intoPunctured P).induced
  left_inv x := by
    change (intoPunctured P).induced ((fromPunctured h₂ h₁ h₀).induced x) = x
    obtain ⟨y,hy,rfl⟩ := (punctured L r).represent x
    rw [MV.Map.induced_cls,MV.Map.induced_cls]
    rfl
  right_inv x := by
    change (fromPunctured h₂ h₁ h₀).induced ((intoPunctured P).induced x) = x
    obtain ⟨y,hy,rfl⟩ := P.complex.represent x
    rw [MV.Map.induced_cls,MV.Map.induced_cls]
    rfl

def univEquiv₀ : (punctured L r).H₀ ≃ₗ[Coeff] P.complex.H₀ where
  toLinearMap := (fromPunctured h₂ h₁ h₀).induced₀
  invFun := (intoPunctured P).induced₀
  left_inv x := by
    change (intoPunctured P).induced₀ ((fromPunctured h₂ h₁ h₀).induced₀ x) = x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (punctured L r).d₁) x
    rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk]
    rfl
  right_inv x := by
    change (fromPunctured h₂ h₁ h₀).induced₀ ((intoPunctured P).induced₀ x) = x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range P.complex.d₁) x
    rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk]
    rfl

variable (Q : (skeleton L.full r).cells.Part)

theorem univEquiv_intoPunctured (x : Q.H₁) :
    univEquiv h₂ h₁ h₀ ((intoPunctured Q).induced x) =
      (Q.incl P (fun i _ => h₂ i) (fun i _ => h₁ i) (fun i _ => h₀ i)).induced x := by
  obtain ⟨y,hy,rfl⟩ := Q.complex.represent x
  change (fromPunctured h₂ h₁ h₀).induced _ = _
  rw [MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls]
  rfl

theorem univEquiv_intoPunctured₀ (x : Q.complex.H₀) :
    univEquiv₀ h₂ h₁ h₀ ((intoPunctured Q).induced₀ x) =
      (Q.incl P (fun i _ => h₂ i) (fun i _ => h₁ i) (fun i _ => h₀ i)).induced₀ x := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range Q.complex.d₁) x
  change (fromPunctured h₂ h₁ h₀).induced₀ _ = _
  rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk,MV.Map.induced₀_mk]
  rfl

end
end WildKnot.ProductTrack
