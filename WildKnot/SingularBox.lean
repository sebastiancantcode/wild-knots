module

public import WildKnot.SingularRetraction

@[expose] public section

/-!
# Suspension and the box pair

The suspension of an open subset X is the complement of the equatorial
copy of the complement of X. The threefold suspension admits a useful
chain-level model using three copies of a closed interval.
-/

namespace WildKnot.Singular
noncomputable section
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def susp (X : Set E) : Set (ℝ × E) := {p | p.1 ≠ 0 ∨ p.2 ∈ X}

def BoundsRel {n : ℕ} (X Y : Set E) (x : Chain E (n+1)) : Prop :=
  ∃ p ∈ onSet (n+2) X, x - boundary (n+1) p ∈ onSet (n+1) Y

abbrev Box (E : Type) := ℝ × ℝ × ℝ × E

def inBox (X : Set E) : Set (Box E) := {p | p.2.2.2 ∈ X}

def boxSide (R : ℝ) (X Y : Set E) : Set (Box E) :=
  {p | p.2.2.2 ∈ Y ∨
    (p.2.2.2 ∈ X ∧ (R ≤ |p.1| ∨ R ≤ |p.2.1| ∨ R ≤ |p.2.2.1|))}

end
end WildKnot.Singular
