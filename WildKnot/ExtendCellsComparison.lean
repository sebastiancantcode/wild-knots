module

public import WildKnot.ExtendCells
public import WildKnot.SingularPathEquiv

@[expose] public section

/-!
# Finite-chain comparison for extended boundary matrices

For all cells and for every subcomplex specified by incidence, the finite
part of an extended complex is canonically the original finite complex.
The corresponding map on homology is a linear equivalence.
-/

namespace WildKnot.Chains
noncomputable section

variable {ι κ ρ : Type}

/-- The finite model before completion. -/
abbrev ordinaryCells (D : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (B : (κ →₀ Coeff) →ₗ[Coeff] (ρ →₀ Coeff)) (sq : ∀ x, B (D x) = 0) : MV.Chain where
  C₂ := ι →₀ Coeff
  C₁ := κ →₀ Coeff
  C₀ := ρ →₀ Coeff
  d₂ := D
  d₁ := B
  sq := sq

variable (w : ι → ℝ) (v : κ → ℝ) (u : ρ → ℝ)
    (D : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (B : (κ →₀ Coeff) →ₗ[Coeff] (ρ →₀ Coeff)) (sq : ∀ x, B (D x) = 0)
    (hD : ∀ i j, D (Finsupp.single i 1) j ≠ 0 →
      w i ≤ v j + ((D (Finsupp.single i 1) j).order : ℝ))
    (hB : ∀ i j, B (Finsupp.single i 1) j ≠ 0 →
      v i ≤ u j + ((B (Finsupp.single i 1) j).order : ℝ))

def extendCells_allMap :
    MV.Map (ordinaryCells D B sq) (extendCells w v u D B sq hD hB).all.finiteComplex where
  f₂ := (packAll w).toLinearMap
  f₁ := (packAll v).toLinearMap
  f₀ := (packAll u).toLinearMap
  comm₂ x := Subtype.ext (extendOperator_pack w v D hD x)
  comm₁ x := Subtype.ext (extendOperator_pack v u B hB x)

def extendCells_allEquiv :
    (ordinaryCells D B sq).H₁ ≃ₗ[Coeff] (extendCells w v u D B sq hD hB).all.finiteComplex.H₁ :=
  LinearEquiv.ofBijective _ ((extendCells_allMap w v u D B sq hD hB).induced_bijective_of_components
    (packAll u).injective (packAll v).bijective (packAll w).surjective)

theorem extendOperator_supported {S : Set ι} {T : Set κ}
    (h : ∀ i ∈ S, ∀ j, (extendOperator w v D hD).entry i j ≠ 0 → j ∈ T)
    {x : ι →₀ Coeff} (hx : x ∈ Finsupp.supported Coeff Coeff S) :
    D x ∈ Finsupp.supported Coeff Coeff T := by
  rw [← pack_supported v,← extendOperator_pack w v D hD]
  exact (extendOperator w v D hD).maps_supported h ((pack_supported _ _ _).mpr hx)

def finitePartBoundary {S : Set ι} {T : Set κ}
    (h : ∀ i ∈ S, ∀ j, (extendOperator w v D hD).entry i j ≠ 0 → j ∈ T) :
    Finsupp.supported Coeff Coeff S →ₗ[Coeff] Finsupp.supported Coeff Coeff T :=
  D.restrict (fun _ hx => extendOperator_supported w v D hD h hx)

variable (V : (extendCells w v u D B sq hD hB).Part)

abbrev ordinaryPart : MV.Chain where
  C₂ := Finsupp.supported Coeff Coeff (show Set ι from V.S₂)
  C₁ := Finsupp.supported Coeff Coeff (show Set κ from V.S₁)
  C₀ := Finsupp.supported Coeff Coeff (show Set ρ from V.S₀)
  d₂ := finitePartBoundary w v D hD V.face₂
  d₁ := finitePartBoundary v u B hB V.face₁
  sq x := Subtype.ext (sq x.val)

def extendCells_partMap :
    MV.Map (ordinaryPart w v u D B sq hD hB V) V.finiteComplex where
  f₂ := (packOn w V.S₂).toLinearMap
  f₁ := (packOn v V.S₁).toLinearMap
  f₀ := (packOn u V.S₀).toLinearMap
  comm₂ x := Subtype.ext (extendOperator_pack w v D hD x.val)
  comm₁ x := Subtype.ext (extendOperator_pack v u B hB x.val)

def extendCells_partEquiv :
    (ordinaryPart w v u D B sq hD hB V).H₁ ≃ₗ[Coeff] V.finiteComplex.H₁ :=
  LinearEquiv.ofBijective _ ((extendCells_partMap w v u D B sq hD hB V).induced_bijective_of_components
    (packOn u V.S₀).injective (packOn v V.S₁).bijective (packOn w V.S₂).surjective)

end
end WildKnot.Chains
