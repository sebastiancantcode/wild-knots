import Quadrisecants.LocalLoops
import Mathlib.GroupTheory.Abelianization.Defs

/-! Local contractions on the kernel of abelianization. -/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {Y H : Type*} [TopologicalSpace Y] [Group H] {o : Y} {W : Set Y}
  (ho : o ∈ W) (φ : FundamentalGroup Y o →* H)

local notation "incl" => FundamentalGroup.map (ContinuousMap.subtypeVal W) (Subtype.mk o ho)

def KillsNullHomology : Prop :=
  ∀ g : FundamentalGroup ↥W ⟨o,ho⟩, Group.Abelianization.of g = 1 → φ (incl g) = 1

theorem kills_of_trivial (zero : (loopImage ho).map φ = ⊥) : KillsNullHomology ho φ := by
  intro g _
  have h : φ (incl g) ∈ (loopImage ho).map φ := ⟨incl g,⟨g,rfl⟩,rfl⟩
  rwa [zero,Subgroup.mem_bot] at h

theorem kills_of_height {C : Type*} [CommGroup C] (height : H →* C)
    (inj : Function.Injective (height.comp ((loopImage ho).map φ).subtype)) :
    KillsNullHomology ho φ := by
  intro g hg
  let m := (height.comp φ).comp incl
  have e : m g = 1 := by
    rw [← Group.Abelianization.lift_apply_of m g, hg, map_one]
  let x : (loopImage ho).map φ := ⟨φ (incl g),⟨incl g,⟨g,rfl⟩,rfl⟩⟩
  have hx : x = 1 := by
    apply inj
    rw [map_one]
    exact e
  exact congrArg Subtype.val hx

end
end Quadrisecants.Trace
