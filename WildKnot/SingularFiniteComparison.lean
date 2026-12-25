module

public import WildKnot.SingularFiniteProjection
public import WildKnot.BoundedNerveProject

@[expose] public section

/-!
# Finite chains and completed homology on a finite cover

The bounded contractions on a finite cover and bounded reductions of overlap
vertices give a comparison without a closed-image assumption on boundaries.
The comparison map on homology is induced by inclusion.
-/

namespace WildKnot.Chains.Cells.Part.ConeCover
noncomputable section
variable {D : Cells} {V : D.Part} (A : V.ConeCover)

def reduction : V.Reduction where
  project := A.project
  bound := A.project_bound
  finite_range := A.project_finite_range
  cycle := A.project_cycle

include A in
theorem inclusion_bijective : Function.Bijective V.includeFinite.induced :=
  ⟨A.reduction.injective,A.reduction.surjective⟩

def completionEquiv (A : V.ConeCover) : V.finiteComplex.H₁ ≃ₗ[Coeff] V.H₁ :=
  A.reduction.equiv

theorem completionEquiv_apply (x : V.finiteComplex.H₁) :
    A.completionEquiv x = V.includeFinite.induced x := rfl

end
end WildKnot.Chains.Cells.Part.ConeCover
