module

public import WildKnot.FramingOuterCoefficients

@[expose] public section

/-!
# The cut-torus contraction in the lifted singular complex

Number the identity cover by a singleton to pass from ordinary path
chains with one sheet to the total-space convention. A homotopy equivalence
and an equality of closed-loop transports now suffice for the cut model.
-/

namespace WildKnot
open PathBar
noncomputable section

namespace Surface.System

variable {X : Type} [TopologicalSpace X] (T : Surface.System X)

def numbering : Numbering (ContinuousMap.id X) T.transport where
  cov := by
    let : CompactSpace X := T.chart.symm.compactSpace
    let : T2Space X := T.chart.symm.t2Space
    exact isLocalHomeomorph_iff_isCoveringMap.mp (Homeomorph.refl X).isLocalHomeomorph
  index := Equiv.ofUnique (Fin 1) ↥({T.base} : Set X)
  action := by
    intro j g
    exact Subsingleton.elim (α := ↥({T.base} : Set X)) _ _

abbrev total := Total.complex (ContinuousMap.id X) T.routes T.transport.χ

def intoSingular : MV.Into T.total T.singular :=
  let e := T.numbering.comparison T.routes
  ⟨e.forward,e.backward,e.left⟩

def totalTransfer {A : MV.Chain} (f : MV.Into A T.total) (r : ℕ) : MV.TorusModel r A :=
  T.transfer (f.trans T.intoSingular).homotopy r

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {b : W}
  {p : C(Y,W)} {R : Routes b} {χ : Loops b →* Coeff}

/-- This applies equally to a closed torus and to an open collar having
the same loop transports on a deformation retract. -/
def ofEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (h : Total.Agree (p.comp e.toFun) R χ (ContinuousMap.id X) T.routes T.transport.χ)
    (r : ℕ) : MV.TorusModel r (Total.complex p R χ) :=
  T.totalTransfer (Total.into_of_agree e h) r

end Surface.System

namespace Clasp.Wall
open TubeLift.Framing
variable (r : ℕ) [NeZero r] (rev : Bool)

def insideMap := (Cyclic.projection r).comp (border r)
def outsideMap (a : ℝ) (ha : 3/4 ≤ a ∧ a ≤ 1) :=
  (Cyclic.projection r).comp (Outer.outer r a ha)

abbrev wallComplex (p : C(Boundary,Complement)) :=
  Total.complex p epi.routes (epi.localSystem r rev).χ

theorem agree : Total.Agree (insideMap r) epi.routes (epi.localSystem r rev).χ
    (ContinuousMap.id Boundary) (boundarySystem r rev).routes
      (boundarySystem r rev).transport.χ := fun _ p => system_agrees r rev p

def innerInto : MV.Into (wallComplex r rev (insideMap r)) (boundarySystem r rev).total :=
  (agree r rev).into

def innerModel : MV.TorusModel r (wallComplex r rev (insideMap r)) :=
  (boundarySystem r rev).totalTransfer (innerInto r rev) r

def outerInto (a : ℝ) (ha : 3/4 ≤ a ∧ a ≤ 1) :
    MV.Into (wallComplex r rev (outsideMap r a ha)) (boundarySystem r rev).total :=
  (Outer.matching r a ha rev).into.trans (innerInto r rev)

def outerModel (a : ℝ) (ha : 3/4 ≤ a ∧ a ≤ 1) :
    MV.TorusModel r (wallComplex r rev (outsideMap r a ha)) :=
  (boundarySystem r rev).totalTransfer (outerInto r rev a ha) r

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {b : W}
  {p : C(Y,W)} {R : Routes b} {χ : Loops b →* Coeff}

/-- To contract the actual cut, agreement on loops in its middle torus
with the preferred lift suffices. -/
def collarModel (e : ContinuousMap.HomotopyEquiv Boundary Y)
    (h : Total.Agree (p.comp e.toFun) R χ (insideMap r) epi.routes
      (epi.localSystem r rev).χ) : MV.TorusModel r (Total.complex p R χ) :=
  (boundarySystem r rev).totalTransfer ((Total.into_of_agree e h).trans (innerInto r rev)) r

end Clasp.Wall
end
end WildKnot
