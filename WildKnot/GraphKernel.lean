module

public import WildKnot.GraphPair

@[expose] public section

/-!
# The graph pair as the kernel of relative projection

The graph is recovered from the chains killed by projection. Surjectivity
on three-chains is only used to lift the boundaries of relative three-chains.
-/

namespace WildKnot
noncomputable section

namespace MV.Map
variable {A B : Chain} (q : Map A B)

/-- The induced differential on a degreewise kernel. -/
def kernel : Chain where
  C₂ := LinearMap.ker q.f₂
  C₁ := LinearMap.ker q.f₁
  C₀ := LinearMap.ker q.f₀
  d₂ := A.d₂.restrict (by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← q.comm₂,hx,map_zero])
  d₁ := A.d₁.restrict (by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← q.comm₁,hx,map_zero])
  sq x := Subtype.ext (A.sq x.val)

def kerIncl : Map q.kernel A where
  f₂ := (LinearMap.ker q.f₂).subtype
  f₁ := (LinearMap.ker q.f₁).subtype
  f₀ := (LinearMap.ker q.f₀).subtype
  comm₂ _ := rfl
  comm₁ _ := rfl

private theorem kerExact {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Coeff X] [Module Coeff Y] (f : X →ₗ[Coeff] Y) :
    Function.Exact (LinearMap.ker f).subtype f := by
  intro x
  constructor
  · exact fun h => ⟨⟨x,h⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

theorem kerShort (h₀ : Function.Surjective q.f₀) (h₁ : Function.Surjective q.f₁)
    (h₂ : Function.Surjective q.f₂) : Short q.kerIncl q where
  inj₀ := Subtype.val_injective
  inj₁ := Subtype.val_injective
  inj₂ := Subtype.val_injective
  exact₀ := kerExact q.f₀
  exact₁ := kerExact q.f₁
  exact₂ := kerExact q.f₂
  surj₀ := h₀
  surj₁ := h₁
  surj₂ := h₂

end MV.Map

namespace Deck.Skeleton
open Chains
variable {r : ℕ} {A D : Skeleton r}

/-- Incidence cancellation in the top two positive degrees extends from the
finite rational model to the completed twisted chain spaces. -/
theorem relative_square₃ (A : Skeleton r) (x : space A.w₃) :
    A.relative.d₂ ((A.d₃.down.twist A.k₃).linear x) = 0 := by
  let C : Cells := {
    I₂ := A.I₃, I₁ := A.I₂, I₀ := A.I₁
    w₂ := A.w₃, w₁ := A.w₂, w₀ := A.w₁
    d₂ := A.d₃.down.twist A.k₃, d₁ := A.d₂.down.twist A.k₂
    sq := (twisted_square _ _ A.chain₃ A.flat₃).on_gen }
  exact C.square x

/-- The relative cut criterion identifies the kernel of the projection
with the graph complex used by the homology comparison. -/
def kernelPair (q : MV.Map A.relative D.relative)
    (q₃ : space A.w₃ →ₗ[Coeff] space D.w₃)
    (comm₃ : ∀ x, (D.d₃.down.twist D.k₃).linear (q₃ x) = q.f₂ ((A.d₃.down.twist A.k₃).linear x))
    (h₀ : Function.Surjective q.f₀) (h₁ : Function.Surjective q.f₁)
    (h₂ : Function.Surjective q.f₂) (h₃ : Function.Surjective q₃)
    (hr : 0 < r) (cuts : D.PowerCuts) : GraphPair r q.kernel A.relative where
  pos := hr
  D := D
  cuts := cuts
  inc := q.kerIncl
  q := q
  short := q.kerShort h₀ h₁ h₂
  lift₃ y := (A.d₃.down.twist A.k₃).linear (h₃ y).choose
  cycle₃ y := A.relative_square₃ (h₃ y).choose
  comm₃ y := (comm₃ _).symm.trans (congrArg (D.d₃.down.twist D.k₃).linear (h₃ y).choose_spec)

end Deck.Skeleton
end
end WildKnot
