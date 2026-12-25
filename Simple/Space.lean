module

public import WildKnot.AngularAxis
public import WildKnot.SingularBox

@[expose] public section
namespace WildKnot.Track
open Set
abbrev E := ℝ × ℝ × ℝ × ℂ
abbrev Base := ℝ × ℝ × ℂ
def upper (a : ℝ) : Set E := {p | a < p.1}
def down (p : E) : Angle × Base := ((p.1 : Angle),p.2)
end WildKnot.Track
