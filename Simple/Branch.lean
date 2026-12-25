module

public import Simple.Blocks

@[expose] public section

namespace WildKnot.Clasp
open TauCeti

/-- A branch built from clasp blocks contributes at least one independent
homology class per insertion at the corresponding degree. -/
theorem branch_injection (a : Candidate Wall.framing) (i : ℕ) :
    ∃ f : Vec (i+1) →ₗ[Coeff]
      (Energy.system a.knot AngularAxis.standard (a.stages (i+1)).degree).H₁,
      Function.Injective f := by
  let _ : Parametric.Selection := ⟨a⟩
  exact Parametric.Ambient.classes i (Parametric.Ambient.binary i)
    (Parametric.Ambient.refine_band i) (Parametric.Ambient.region_injective i)

end WildKnot.Clasp
