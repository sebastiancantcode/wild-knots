module

public import Product.Space
public import Product.Charts
public import WildKnot.Window
public import WildKnot.ComplementSystem

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

namespace WildKnot.ProductTrack
variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [FiniteDimensional ℝ WZ]
open Set Topology Filter unitInterval
noncomputable section

theorem open_free : IsOpen {p : C(N,WZ) × WZ | p.2 ∉ range p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hh : ∀ᶠ q : C(N,WZ) × WZ in 𝓝 p, ∀ z ∈ (univ : Set N), q.1 z ≠ q.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have c : Continuous (fun y : (C(N,WZ) × WZ) × N => y.1.1 y.2) := by fun_prop
    exact (isClosed_eq c continuous_fst.snd).isOpen_compl.eventually_mem
      (show (p,z) ∈ _ from fun h => hp ⟨z,h⟩)
  filter_upwards [hh] with q h
  exact fun ⟨z,hz⟩ => h z trivial hz

def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

@[fun_prop] theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

def point (p : (Base WZ)) : WZ := p.2
@[fun_prop] theorem point_cont : Continuous (point (WZ := WZ)) := continuous_snd

def endpoint (e : Bool) : ℝ := if e then 2 else -1
def collar (e : Bool) (t : ℝ) : Prop := if e then 3/2 < t else t < -1/2

variable (f : C(I, C(N,WZ))) (q : Charts.AngularAxis WZ)

/-- Extend constantly on both ends of the isotopy. -/
def free (p : (Base WZ)) : Prop := point p ∈ Charts.domain (f (clip p.1)) q
def domain : Set (Base WZ) := {p | p.1 ∈ Icc (-1 : ℝ) 2 ∧ free f q p}
def slice (e : Bool) : Set (Base WZ) := {p | p ∈ domain f q ∧ p.1 = endpoint e}

def lifted : Set (E WZ) := {p | p.2 ∈ domain f q ∧ (p.1 : Angle) = q.angle (point p.2)}
def liftedEnd (e : Bool) : Set (E WZ) := {p | p ∈ lifted f q ∧ p.2.1 = endpoint e}

/-- An open thickening in the height direction. -/
def region (b ε : ℝ) : Set (E WZ) :=
  {p | b < p.1 ∧ p.2.1 ∈ Ioo (-2 : ℝ) 3 ∧ free f q p.2 ∧
    dist (p.1 : Angle) (q.angle (point p.2)) < ε}
def cap (e : Bool) (b ε : ℝ) : Set (E WZ) :=
  {p | p ∈ region f q b ε ∧ collar e p.2.1}

end
end WildKnot.ProductTrack
