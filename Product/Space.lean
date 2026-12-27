module

public import WildKnot.AngularAxis
public import WildKnot.SingularBox

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false
namespace WildKnot.ProductTrack
open Set
abbrev E (Z : Type) := ℝ × ℝ × Z
abbrev Base (Z : Type) := ℝ × Z
def upper (a : ℝ) : Set (E WZ) := {p | a < p.1}
def down (p : (E WZ)) : Angle × (Base WZ) := ((p.1 : Angle),p.2)
end WildKnot.ProductTrack
