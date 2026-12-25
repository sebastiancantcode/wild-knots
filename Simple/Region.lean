module

public import Simple.Space
public import WildKnot.Window
public import WildKnot.ComplementSystem

@[expose] public section

namespace WildKnot.Track
open Set Topology unitInterval
noncomputable section

def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

@[fun_prop] theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

def point (p : Base) : ℂ × ℝ := (p.2.2,p.2.1)
@[fun_prop] theorem point_cont : Continuous point := continuous_snd.snd.prodMk continuous_snd.fst

def endpoint (e : Bool) : ℝ := if e then 2 else -1
def collar (e : Bool) (t : ℝ) : Prop := if e then 3/2 < t else t < -1/2

variable (f : C(I, Curves)) (q : AngularAxis)

/-- Extend constantly on both ends of the isotopy. -/
def free (p : Base) : Prop := point p ∈ Energy.domain (f (clip p.1)) q
def domain : Set Base := {p | p.1 ∈ Icc (-1 : ℝ) 2 ∧ free f q p}
def slice (e : Bool) : Set Base := {p | p ∈ domain f q ∧ p.1 = endpoint e}

def lifted : Set E := {p | p.2 ∈ domain f q ∧ (p.1 : Angle) = q.angle (point p.2)}
def liftedEnd (e : Bool) : Set E := {p | p ∈ lifted f q ∧ p.2.1 = endpoint e}

/-- An open thickening in the height direction. -/
def region (b ε : ℝ) : Set E :=
  {p | b < p.1 ∧ p.2.1 ∈ Ioo (-2 : ℝ) 3 ∧ free f q p.2 ∧
    dist (p.1 : Angle) (q.angle (point p.2)) < ε}
def cap (e : Bool) (b ε : ℝ) : Set E :=
  {p | p ∈ region f q b ε ∧ collar e p.2.1}

end
end WildKnot.Track
