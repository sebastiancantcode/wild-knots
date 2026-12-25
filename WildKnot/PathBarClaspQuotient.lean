module

public import WildKnot.PathBarClasp
public import WildKnot.PathBarQuotient

@[expose] public section

/-!
# A quotient of the clasp group suffices for nonvanishing

The signs here refer to the diagram. In the crossing convention used for
the geometric holonomy, an increasing angular turn gives total B exponent
minus one. We accordingly number the sheets by the negatives of their
angular indices. Either orientation of the scalar character is allowed.
-/

namespace WildKnot.Clasp
open PathBar Fox Cyclic
noncomputable section

/-- Holonomy onto the diagram group, calibrated on the outer component. -/
structure Epimorphism where
  base : Complement
  routes : PathBar.Routes base
  f : Loops base →* Link
  onto : Function.Surjective f
  calibrated : ∀ g, Link.exponent true (f g) = -winding g

namespace Epimorphism
variable (P : Epimorphism) (r : ℕ) [NeZero r] (rev : Bool)

/-- The diagram character uses the selected signs on both meridians. -/
abbrev diagram := Link.system (cyclic r) (Presentation.t_ne_signed rev)
  (Presentation.s_ne_signed rev)

abbrev localSystem := (diagram r rev).pullback P.f

theorem action (j : Fin r) (g : Loops P.base) :
    (P.localSystem r rev).act j g = j + (-winding g) • (1 : Fin r) := by
  rw [← P.calibrated g]
  change (diagram r rev).act j (P.f g) = _
  obtain ⟨u,hu⟩ := (show Function.Surjective Link.word from Quotient.mk_surjective) (P.f g)
  rw [← hu,Link.exponent_word]
  exact sheet_cyclic j u

def numbering : Numbering (projection r) (P.localSystem r rev) where
  cov := cov r
  index := (Equiv.neg (Fin r)).trans (index r P.base)
  action j g := by
    change (cov r).monodromy g.unop.toPath (index r P.base (-j)) =
      index r P.base (-(P.localSystem r rev).act j g)
    rw [monodromy,P.action,neg_smul,neg_add,neg_neg]

/-- Labelled singular chains downstairs. -/
abbrev paths := Singular.complex P.routes (P.localSystem r rev)

/-- Twisted singular chains in the actual complement of the lifted core. -/
abbrev total := Total.complex (projection r) P.routes (P.localSystem r rev).χ

def totalComparison : Comparison (P.total r rev) (P.paths r rev) :=
  (P.numbering r rev).comparison P.routes

def diagramEquiv : (diagram r rev).bar.H₁ ≃ₗ[Coeff] Piece (cyclic r) rev :=
  (Link.presents (cyclic r) (Presentation.t_ne_signed rev)
    (Presentation.s_ne_signed rev)).matrixEquiv

def pathToPiece : (P.paths r rev).H₁ →ₗ[Coeff] Piece (cyclic r) rev :=
  (diagramEquiv r rev).toLinearMap.comp (((diagram r rev).sendBar P.f).induced.comp
    (Singular.barEquiv P.routes (P.localSystem r rev)).toLinearMap)

theorem pathToPiece_surjective : Function.Surjective (P.pathToPiece r rev) :=
  (diagramEquiv r rev).surjective.comp (((diagram r rev).sendBar_surjective P.f P.onto).comp
    (Singular.barEquiv P.routes (P.localSystem r rev)).surjective)

def toPiece : (P.total r rev).H₁ →ₗ[Coeff] Piece (cyclic r) rev :=
  (P.pathToPiece r rev).comp (P.totalComparison r rev).equiv.toLinearMap

theorem toPiece_surjective : Function.Surjective (P.toPiece r rev) :=
  (P.pathToPiece_surjective r rev).comp (P.totalComparison r rev).equiv.surjective

theorem totalNonzero : Nontrivial (P.total r rev).H₁ := by
  let : Nontrivial (Piece (cyclic r) rev) := by
    cases rev
    · exact (Cover.both _ (NeZero.pos r)).1
    · exact (Cover.both _ (NeZero.pos r)).2
  exact (P.toPiece_surjective r rev).nontrivial

end Epimorphism
end
end WildKnot.Clasp
