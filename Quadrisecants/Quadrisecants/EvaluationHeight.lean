import Quadrisecants.TailEvaluation
import Quadrisecants.LocalLoops
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# A loop of unit height

Only the class of the integral step function is needed. It is unchanged
by the choice of an additive constant in the evaluation of a loop.
-/

namespace Quadrisecants.TailEvaluation

variable {Y H : Type*} [TopologicalSpace Y] [Group H] {W : Set Y} {o : Y}
    (ho : o ∈ W) (φ : FundamentalGroup Y o →* H) (height : H →* Multiplicative ℤ)
    {P : Set ℝ} {p : ℝ} {a b : P}

local notation "incl" => FundamentalGroup.map (ContinuousMap.subtypeVal W) (Subtype.mk o ho)

/-- An integral evaluation of the step class supplies a loop in the
smaller space with the specified height in the larger complement. -/
theorem unit_height_of_step (hp : p ∉ P) (ha : a.val ≤ p) (hb : p ≤ b.val)
    (D : FundamentalGroup ↥W ⟨o, ho⟩ → ↥P → ℤ)
    (realize : ∃ g, normalize a (D g) = normalize a ⇑(step ℤ hp))
    (natural : ∀ g, (height (φ (incl g))).toAdd = D g b - D g a) :
    ∃ g ∈ Trace.loopImage ho, (height (φ g)).toAdd = 1 := by
  obtain ⟨g, hg⟩ := realize
  refine ⟨incl g, ⟨g, rfl⟩, ?_⟩
  exact (natural g).trans ((congrFun hg b).trans (endpoint_difference hp ha hb))

/-- Surjectivity is required only modulo constants. -/
theorem unit_height (hp : p ∉ P) (ha : a.val ≤ p) (hb : p ≤ b.val)
    (D : FundamentalGroup ↥W ⟨o, ho⟩ → ↥P → ℤ)
    (onto : ∀ u : LocallyConstant P ℤ, ∃ g, normalize a (D g) = normalize a ⇑u)
    (natural : ∀ g, (height (φ (incl g))).toAdd = D g b - D g a) :
    ∃ g ∈ Trace.loopImage ho, (height (φ g)).toAdd = 1 :=
  unit_height_of_step ho φ height hp ha hb D (onto (step ℤ hp)) natural

/-- One may start with the integral evaluation on the abelianization
of the smaller group, and then choose a based loop representing it. -/
theorem unit_height_of_abelianization (hp : p ∉ P) (ha : a.val ≤ p) (hb : p ≤ b.val)
    (D : Group.Abelianization (FundamentalGroup ↥W ⟨o, ho⟩) → ↥P → ℤ)
    (onto : ∀ u : LocallyConstant P ℤ, ∃ z, normalize a (D z) = normalize a ⇑u)
    (natural : ∀ g, (height (φ (incl g))).toAdd =
      D (Group.Abelianization.of g) b - D (Group.Abelianization.of g) a) :
    ∃ g ∈ Trace.loopImage ho, (height (φ g)).toAdd = 1 := by
  apply unit_height_of_step ho φ height hp ha hb (fun g => D (Group.Abelianization.of g)) _ natural
  obtain ⟨z, hz⟩ := onto (step ℤ hp)
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ z
  exact ⟨g, hz⟩

end Quadrisecants.TailEvaluation
