module

public import WildKnot.EnergyBoundaries
public import WildKnot.AngularAxis

@[expose] public section

/-!
# A specific system of completed complexes

Take the angular coordinate and the continuous projector phase on the
complement of the curve in the domain of the chosen axis. No claim
about local invariance or calibration of the phase is used here.
-/

namespace WildKnot.Energy
open Topology Set unitInterval
noncomputable section

def domain (K : Curves) (q : AngularAxis) := q.domain \ range K

def axis (K : Curves) (q : AngularAxis) : C(↥(domain K q),Angle) :=
  ⟨fun x => q.angle x.val, continuous_iff_continuousAt.mpr
    fun x => (q.continuousAt x.property.1).comp continuousAt_subtypeVal⟩

def berry (K : Curves) (q : AngularAxis) : C(↥(domain K q),Angle) :=
  Berry.phaseOn K ⟨Subtype.val,continuous_subtypeVal⟩ (fun x => x.property.2)

def phases (K : Curves) (q : AngularAxis) := (axis K q).prodMk (berry K q)

def system : System := fun K q r => (cells (phases K q) r).all.complex

/-- A closed motion which makes one forward turn in the first coordinate. -/
structure Motion {X : Type} [TopologicalSpace X] (p : C(X,Target)) where
  F : C(I × X,X)
  start : ∀ x, F (0,x) = x
  finish : ∀ x, F (1,x) = x
  turn : ∀ (a : I) x, (p (F (a,x))).1 = (p x).1 + (a.val : Angle)

end
end WildKnot.Energy
