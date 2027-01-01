import Quadrisecants.TraceChoices
import Quadrisecants.EssentialBall

/-! Fiber cuts give all the choices required by the trace. The remaining
degree input is an integer index on isolating open subsets. -/

namespace Quadrisecants

open Set Fiber Trace Metric

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- A refinement of the base cover together with a lift of the
prescribed transitions. For every open W, a section over its preimage
gives a section on W for the same lift. -/
def Trace.Descends {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
    {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N} (A : Atlas f U g q d) : Prop :=
  ∃ (i : Y → ι) (V : Y → Set Y), (∀ y, IsOpen (V y) ∧ y ∈ V y ∧ V y ⊆ U (i y)) ∧
    ∃ a, Lifts id V (fun s t => g (i s) (i t)) q (fun s t => d (i s) (i t)) a ∧
      ∀ W, IsOpen W → Nonempty (A.Trivial W) →
        ∃ b, Origin id V (fun s t => g (i s) (i t)) a W b

theorem Trace.Atlas.descend [T2Space X] {f : X → Y} {U : ι → Set Y}
    {g : ι → ι → Y → (M →ₗ[ℚ] M)} {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
    (A : Atlas f U g q d) (hf : IsProperMap f) (sur : Function.Surjective f)
    {r s : X → ℝ} (cr : Continuous r) (cs : Continuous s)
    (nc : ∀ y, NoCorner (f ⁻¹' {y}) r s) (D : LocalIndex f) :
    Descends A := by
  obtain ⟨C⟩ := A.choose hf sur cr cs nc
  obtain ⟨a,ha,hW⟩ := transfer hf (D.conservedOn hf) C.op C.lifts
  refine ⟨C.i,C.V,fun y => ⟨C.op y,C.mem y,C.sub y⟩,a,ha,?_⟩
  rintro W ho ⟨t⟩
  exact hW W ho ⟨_,C.origin t⟩

namespace Family.Patch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K}

/-- Transfer on the actual secant box, over any smaller open set. -/
theorem transfer (P : Patch w L U) (h : Local.marked K = ∅) (c : Coordinates w)
    {r : ℝ} (ballData : P.BallData r) {O : Set E} (sub : O ⊆ ball 0 r) (ho : IsOpen O)
    (D : LocalIndex (restricted P.mapPoint P.solid O))
    {V : ι → Set ↥O} {g : ι → ι → ↥O → (M →ₗ[ℚ] M)} {q : M →ₗ[ℚ] N} {d : ι → ι → ↥O → N}
    (A : Atlas (restricted P.mapPoint P.solid O) V g q d) : Descends A := by
  obtain ⟨_,hf,sur⟩ := ballData.proper O sub ho
  refine A.descend hf sur ((c.cx.comp continuous_fst).comp continuous_subtype_val)
    ((c.cy.comp continuous_fst).comp continuous_subtype_val) ?_ D
  intro a
  have maps : MapsTo Subtype.val (restricted P.mapPoint P.solid O ⁻¹' {a})
      (P.solid ∩ P.mapPoint ⁻¹' {a.val}) :=
    fun i hi => ⟨i.property.1,congrArg Subtype.val
      (show restricted P.mapPoint P.solid O i = a from hi)⟩
  exact (P.noCorner h c a).pull maps Subtype.val_injective.injOn

end Family.Patch
end Quadrisecants
