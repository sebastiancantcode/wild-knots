module

public import WildKnot.SingularExcision
public import WildKnot.EnergyRestriction
public import WildKnot.BoundedNerveRanks

@[expose] public section

/-!
# Uniform bounds for a single angular good cover

The same finite family of charts controls all exponents. The bounded
operators depend on the exponent, but the number of charts and the
finite family of roots for the overlaps do not.
-/

namespace WildKnot
noncomputable section
open Module Chains Topology Set

namespace MV.Map
variable {A B : Chain} (F : Map A B)

def induced₀ : A.H₀ →ₗ[Coeff] B.H₀ :=
  (LinearMap.range A.d₁).mapQ (LinearMap.range B.d₁) F.f₀ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,F.comm₁ x⟩)

theorem induced₀_mk (x : A.C₀) :
    F.induced₀ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F.f₀ x) :=
  Submodule.mapQ_apply _ _ _ x

theorem induced₀_surjective (h : Function.Surjective F.f₀) :
    Function.Surjective F.induced₀ := by
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range B.d₁) z
  obtain ⟨y,rfl⟩ := h x
  exact ⟨_,F.induced₀_mk y⟩

theorem induced₀_injective (h : Function.Injective F.f₀)
    (hb : ∀ x : B.C₁, ∃ y : A.C₁, B.d₁ (F.f₁ y) = B.d₁ x) :
    Function.Injective F.induced₀ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.d₁) z
  rw [induced₀_mk,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨y,hy⟩ := hz
  obtain ⟨w,hw⟩ := hb y
  rw [F.comm₁,hy] at hw
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,h hw⟩

end MV.Map

namespace Chains.Cells.Part
variable {D E : Cells} {V W : D.Part} {U : E.Part}

def Gauge.equiv₀ (g : V.Gauge U) : V.complex.H₀ ≃ₗ[Coeff] U.complex.H₀ :=
  LinearEquiv.ofBijective g.map.induced₀
    ⟨g.map.induced₀_injective g.g₀.equiv.injective (fun x =>
      ⟨_, congrArg U.complex.d₁ (g.g₁.equiv.apply_symm_apply x)⟩),
      g.map.induced₀_surjective g.g₀.equiv.surjective⟩

def Refinement.equiv₀ (A : V.Refinement W) (h : W.S₀ ⊆ V.S₀) :
    V.complex.H₀ ≃ₗ[Coeff] W.complex.H₀ := by
  refine LinearEquiv.ofBijective A.inclusion.induced₀
    ⟨A.inclusion.induced₀_injective ?_ ?_,A.inclusion.induced₀_surjective ?_⟩
  · exact fun _ _ e => Subtype.ext (congrArg (fun y : W.complex.C₀ => y.val) e)
  · intro x
    refine ⟨⟨A.P.linear x.val,A.P.maps_supported A.small₁ x.property⟩,?_⟩
    have he := congrArg D.d₁.linear (A.moved x.val x.property)
    rw [map_add,D.square,zero_add] at he
    exact Subtype.ext he
  · exact fun x => ⟨⟨x.val,supported_mono D.w₀ h x.property⟩,rfl⟩

end Chains.Cells.Part

namespace Energy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def embeddingEquiv₀ (p : C(X,Target)) (r : ℕ) (f : C(Y,X)) (hf : IsEmbedding f) :
    (cells (p.comp f) r).all.complex.H₀ ≃ₗ[Coeff] (part p r (range f)).complex.H₀ :=
  (Restriction.gauge f p r hf).equiv₀

namespace GoodCover
variable {p : C(X,Target)} (A : GoodCover p) (r : ℕ)

def cost : ℕ := (Fintype.card A.J ^ 2 + 1) * (range A.root).ncard

theorem one_bound : Module.Finite Coeff (cells p r).all.H₁ ∧
    finrank Coeff (cells p r).all.H₁ ≤ A.cost := by
  obtain ⟨hf,hb⟩ := (A.coneCover r).one_bound
  let e := (A.refinement r).equiv
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,?_⟩
  rw [← e.finrank_eq]
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem zero_bound : Module.Finite Coeff (cells p r).all.complex.H₀ ∧
    finrank Coeff (cells p r).all.complex.H₀ ≤ A.cost := by
  obtain ⟨hf,hb⟩ := (A.coneCover r).zero_bound (fun x _ => A.cover x)
    (fun i _ h => ⟨i,h⟩)
  let e := (A.refinement r).equiv₀ fun _ _ => trivial
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,?_⟩
  rw [← e.finrank_eq]
  exact hb.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end GoodCover
end Energy
end
end WildKnot
