import Quadrisecants.TraceAtlas
import Quadrisecants.AffinePath

/-!
# Affine lifts in source coordinates

Each target chart has its own cover of the full preimage. Translations
compare these local origins, including origins above different charts.
-/

namespace Quadrisecants.Trace
open Set
noncomputable section

universe u v t m n z
variable {X : Type u} {Y : Type v} {ι : Type t} {M : Type m} {N : Type n}
  [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

structure Source (f : X → Y) (U : ι → Set Y) (g : ι → ι → Y → (M →ₗ[ℚ] M))
    (q : M →ₗ[ℚ] N) (d : ι → ι → Y → N) where
  κ : Type z
  τ : κ → ι
  V : κ → Set X
  b : κ → κ → X → M
  opens : ∀ a, IsOpen (V a)
  sub : ∀ a x, x ∈ V a → f x ∈ U (τ a)
  cover : ∀ i x, f x ∈ U i → ∃ a, τ a = i ∧ x ∈ V a
  lifts : Lifts id V (fun a b x => g (τ a) (τ b) (f x)) q
    (fun a b x => d (τ a) (τ b) (f x)) b

namespace Source
variable {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}

def SectionOn (A : Source f U g q d) (W : Set Y) : Prop :=
  ∃ t, Origin id A.V (fun a b x => g (A.τ a) (A.τ b) (f x)) A.b (f ⁻¹' W) t

end Source
end
end Quadrisecants.Trace
