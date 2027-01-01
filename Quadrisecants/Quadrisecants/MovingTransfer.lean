import Quadrisecants.MovingIndex
import Quadrisecants.SecantTransfer

/-! Transfer on the moving secant family. The chart lift on the target
works for all open sets on which a section upstairs is given. -/

namespace Quadrisecants
open Set Fiber Trace Metric
namespace Family.Patch

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}

/-- No choice of weights or surjectivity hypothesis is needed. -/
theorem Moving.transfer (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    {V : ι → Set ↥O} {g : ι → ι → ↥O → (M →ₗ[ℚ] M)} {q : M →ₗ[ℚ] N} {d : ι → ι → ↥O → N}
    (A : Atlas (restricted P.mapPoint P.solid O) V g q d) : Descends A := by
  let D := m.localIndex s
  refine A.descend (m.diagram s).proper D.surjective
    ((c.cx.comp continuous_fst).comp continuous_subtype_val)
    ((c.cy.comp continuous_fst).comp continuous_subtype_val) ?_ D
  intro a
  have maps : MapsTo Subtype.val (restricted P.mapPoint P.solid O ⁻¹' {a})
      (P.solid ∩ P.mapPoint ⁻¹' {a.val}) :=
    fun i hi => ⟨i.property.1,congrArg Subtype.val
      (show restricted P.mapPoint P.solid O i = a from hi)⟩
  exact (P.noCorner h c a).pull maps Subtype.val_injective.injOn

end Family.Patch
end Quadrisecants


