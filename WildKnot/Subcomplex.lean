module

public import WildKnot.SubcomplexSupport
public import WildKnot.Mayer

@[expose] public section

/-!
# Mayer–Vietoris for completed subcomplexes

Simplices in each degree have weights, with finite-column boundary matrices.
Subcomplexes are specified by sets closed under nonzero incidence. This file
derives the chain-level short exact sequence and its homology consequences
directly from this incidence condition.
-/

namespace WildKnot.Chains
noncomputable section

/-- The three degrees relevant for first homology. -/
structure Cells where
  I₂ : Type
  I₁ : Type
  I₀ : Type
  w₂ : I₂ → ℝ
  w₁ : I₁ → ℝ
  w₀ : I₀ → ℝ
  d₂ : Operator w₂ w₁ 0
  d₁ : Operator w₁ w₀ 0
  sq : ∀ i, d₁.act (d₂.act (gen w₂ i)) = 0

namespace Cells

variable (D : Cells)

theorem square (x : space D.w₂) : D.d₁.linear (D.d₂.linear x) = 0 := by
  have e : D.d₁.act.comp D.d₂.act = 0 :=
    TauCeti.NovikovModule.lhom_ext (D.d₁.continuous_act.comp D.d₂.continuous_act)
      continuous_const D.sq
  apply (coordinates D.w₀).injective
  rw [map_zero, Operator.coordinates_linear, Operator.coordinates_linear]
  exact DFunLike.congr_fun e (coordinates D.w₂ x)

/-- A family of cells closed under boundary faces. -/
structure Part where
  S₂ : Set D.I₂
  S₁ : Set D.I₁
  S₀ : Set D.I₀
  face₂ : ∀ i ∈ S₂, ∀ j, D.d₂.entry i j ≠ 0 → j ∈ S₁
  face₁ : ∀ i ∈ S₁, ∀ j, D.d₁.entry i j ≠ 0 → j ∈ S₀

def all : D.Part where
  S₂ := Set.univ
  S₁ := Set.univ
  S₀ := Set.univ
  face₂ _ _ _ _ := trivial
  face₁ _ _ _ _ := trivial

namespace Part
variable {D} (U V : D.Part)

def inter : D.Part where
  S₂ := U.S₂ ∩ V.S₂
  S₁ := U.S₁ ∩ V.S₁
  S₀ := U.S₀ ∩ V.S₀
  face₂ i hi j h := ⟨U.face₂ i hi.1 j h, V.face₂ i hi.2 j h⟩
  face₁ i hi j h := ⟨U.face₁ i hi.1 j h, V.face₁ i hi.2 j h⟩

def union : D.Part where
  S₂ := U.S₂ ∪ V.S₂
  S₁ := U.S₁ ∪ V.S₁
  S₀ := U.S₀ ∪ V.S₀
  face₂ i hi j h := hi.imp (fun hu => U.face₂ i hu j h) (fun hv => V.face₂ i hv j h)
  face₁ i hi j h := hi.imp (fun hu => U.face₁ i hu j h) (fun hv => V.face₁ i hv j h)

def complex : MV.Chain where
  C₂ := supported D.w₂ U.S₂
  C₁ := supported D.w₁ U.S₁
  C₀ := supported D.w₀ U.S₀
  d₂ := D.d₂.linear.restrict (fun _ h => D.d₂.maps_supported U.face₂ h)
  d₁ := D.d₁.linear.restrict (fun _ h => D.d₁.maps_supported U.face₁ h)
  sq x := Subtype.ext (D.square x.val)

abbrev H₁ := U.complex.H₁

def fromInter : MV.Map (U.inter V).complex (U.complex.prod V.complex) where
  f₂ := diagonal D.w₂ U.S₂ V.S₂
  f₁ := diagonal D.w₁ U.S₁ V.S₁
  f₀ := diagonal D.w₀ U.S₀ V.S₀
  comm₂ x := Prod.ext rfl (Subtype.ext (map_neg D.d₂.linear x.val))
  comm₁ x := Prod.ext rfl (Subtype.ext (map_neg D.d₁.linear x.val))

def toUnion : MV.Map (U.complex.prod V.complex) (U.union V).complex where
  f₂ := glue D.w₂ U.S₂ V.S₂
  f₁ := glue D.w₁ U.S₁ V.S₁
  f₀ := glue D.w₀ U.S₀ V.S₀
  comm₂ x := Subtype.ext (map_add D.d₂.linear x.1.val x.2.val)
  comm₁ x := Subtype.ext (map_add D.d₁.linear x.1.val x.2.val)

/-- The chain sequence of a union of two subcomplexes is short exact. -/
theorem short : MV.Short (U.fromInter V) (U.toUnion V) where
  inj₀ := diagonal_injective _ _ _
  inj₁ := diagonal_injective _ _ _
  inj₂ := diagonal_injective _ _ _
  exact₀ := exact_support _ _ _
  exact₁ := exact_support _ _ _
  exact₂ := exact_support _ _ _
  surj₀ := glue_surjective _ _ _
  surj₁ := glue_surjective _ _ _
  surj₂ := glue_surjective _ _ _

def boundaryMap : (U.inter V).H₁ →ₗ[Coeff] U.H₁ × V.H₁ :=
  (U.complex.prodEquiv V.complex).toLinearMap.comp (U.fromInter V).induced

def gluingMap : U.H₁ × V.H₁ →ₗ[Coeff] (U.union V).H₁ :=
  (U.toUnion V).induced.comp (U.complex.prodEquiv V.complex).symm.toLinearMap

/-- Exactness in degree one requires no connectivity or finiteness assumptions. -/
theorem exactness : Function.Exact (U.boundaryMap V) (U.gluingMap V) :=
  (U.short V).exact_prod

theorem surjective (h₀ : Function.Surjective (U.inter V).complex.d₁) :
    Function.Surjective (U.gluingMap V) :=
  (U.short V).surj_prod h₀

/-- A gluing surface with vanishing H₀ and H₁ gives actual summands. -/
def cutEquiv (h₀ : Function.Surjective (U.inter V).complex.d₁)
    (h₁ : Function.Exact (U.inter V).complex.d₂ (U.inter V).complex.d₁) :
    (U.H₁ × V.H₁) ≃ₗ[Coeff] (U.union V).H₁ :=
  (U.short V).cutEquiv h₀ h₁

theorem finite (h : U.S₁.Finite) : Module.Finite Coeff U.H₁ := by
  let : Module.Finite Coeff U.complex.C₁ := supported_finite D.w₁ U.S₁ h
  exact Module.Finite.of_surjective U.complex.boundaries.mkQ
    (Submodule.Quotient.mk_surjective _)

theorem bound (h : U.S₁.Finite) :
    Module.finrank Coeff U.H₁ ≤ U.S₁.ncard := by
  let : Fintype U.S₁ := h.fintype
  let : Module.Finite Coeff U.complex.C₁ := supported_finite D.w₁ U.S₁ h
  calc
    _ ≤ Module.finrank Coeff U.complex.cycles :=
      U.complex.boundaries.finrank_quotient_le
    _ ≤ Module.finrank Coeff U.complex.C₁ :=
      U.complex.cycles.finrank_le
    _ = U.S₁.ncard := by
      change Module.finrank Coeff (supported D.w₁ U.S₁) = U.S₁.ncard
      rw [(finiteEquiv D.w₁ U.S₁ h).finrank_eq, Module.finrank_pi, Set.fintypeCard_eq_ncard]

end Part
end Cells

namespace FillingData
variable (D : FillingData)

/-- Underlying twisted chain complex of the perturbation argument. -/
def cells : Cells where
  I₂ := D.upper
  I₁ := D.middle
  I₀ := D.lower
  w₂ := D.w
  w₁ := D.v
  w₀ := D.u
  d₂ := D.d.twist D.k
  d₁ := D.b.twist D.l
  sq := D.sq

theorem exact_laurent : Function.Exact D.cells.d₂.linear D.cells.d₁.linear := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (energy D.v).exists_mem (coordinates D.v x)
    obtain ⟨p,hp,_⟩ := D.laurent x a hx ((mem_filtration_iff D.v x a).mp ha)
    exact ⟨p,hp⟩
  · rintro ⟨p,rfl⟩
    exact D.cells.square p

theorem homology_zero : Subsingleton D.cells.all.H₁ := by
  apply D.cells.all.complex.vanishing.mpr
  intro x
  constructor
  · intro hx
    have hz : D.cells.d₁.linear x.val = 0 := congrArg Subtype.val hx
    obtain ⟨p,hp⟩ := (D.exact_laurent _).mp hz
    exact ⟨⟨p,fun i hi => (hi trivial).elim⟩,Subtype.ext hp⟩
  · rintro ⟨p,rfl⟩
    exact D.cells.all.complex.sq p

end FillingData
end
end WildKnot.Chains
