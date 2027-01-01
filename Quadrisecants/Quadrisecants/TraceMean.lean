import Quadrisecants.FiberSum
import Mathlib.Topology.Maps.Proper.Basic

/-! Normalized sums respect the affine equations for transitions. -/
namespace Quadrisecants.Trace
open Set
noncomputable section

variable {X Y M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y}

def Parallel (S : Set X) (v : X → M) : Prop :=
  IsLocallyConstant (fun x : S => v x.val)

variable (hf : IsProperMap f) (μ : ∀ y : Y, Weights ↥(f ⁻¹' {y}))

def onFiber (p : X → M) (y : Y) : LocallyConstant ↥(f ⁻¹' {y}) M := by
  classical
  exact if h : IsLocallyConstant (fun x : ↥(f ⁻¹' {y}) => p x.val)
    then ⟨_,h⟩ else LocallyConstant.const _ 0

omit [TopologicalSpace Y] [Module ℚ M] in
theorem Parallel.restrict {O : Set Y} {p : X → M} (h : Parallel (f ⁻¹' O) p)
    {y : Y} (hy : y ∈ O) (x : ↥(f ⁻¹' {y})) : onFiber (f := f) p y x = p x.val := by
  have s : f ⁻¹' {y} ⊆ f ⁻¹' O := preimage_mono (singleton_subset_iff.mpr hy)
  have lc : IsLocallyConstant (fun x : ↥(f ⁻¹' {y}) => p x.val) :=
    IsLocallyConstant.comp_continuous (g := fun x : ↥(f ⁻¹' O) => p x.val) h (continuous_inclusion s)
  rw [onFiber,dite_eq_left lc]
  rfl

def mean (hf : IsProperMap f) (μ : ∀ y : Y, Weights ↥(f ⁻¹' {y}))
    (p : X → M) (y : Y) : M :=
  let _ : CompactSpace ↥(f ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
  (μ y).integrate (onFiber p y)

theorem mean_lift {p : X → M} {y : Y} {b : N} (q : M →ₗ[ℚ] N)
    (hp : ∀ x : ↥(f ⁻¹' {y}), onFiber (f := f) p y x = p x.val)
    (he : ∀ x, f x = y → q (p x) = b) :
    q (mean hf μ p y) = b := by
  let _ : CompactSpace ↥(f ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
  have eq : (onFiber (f := f) p y).map q = LocallyConstant.const _ b :=
    DFunLike.ext _ _ fun x => (congrArg q (hp x)).trans (he x x.property)
  exact ((μ y).integrate_map q _).symm.trans
    ((congrArg (μ y).integrate eq).trans ((μ y).integrate_const b))

theorem mean_affine {p q r : X → M} {y : Y} (g : M →ₗ[ℚ] M)
    (hp : ∀ x : ↥(f ⁻¹' {y}), onFiber (f := f) p y x = p x.val)
    (hq : ∀ x : ↥(f ⁻¹' {y}), onFiber (f := f) q y x = q x.val)
    (hr : ∀ x : ↥(f ⁻¹' {y}), onFiber (f := f) r y x = r x.val)
    (he : ∀ x, f x = y → p x = q x + g (r x)) :
    mean hf μ p y = mean hf μ q y + g (mean hf μ r y) := by
  let _ : CompactSpace ↥(f ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
  unfold mean
  rw [← (μ y).integrate_map]
  apply (μ y).integrate_add_of_eq
  intro x
  change onFiber p y x = onFiber q y x + g (onFiber r y x)
  rw [hp,hq,hr,he x x.property]

end
end Quadrisecants.Trace
