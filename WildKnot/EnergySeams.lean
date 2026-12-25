module

public import WildKnot.EnergyCuts
public import WildKnot.SingularExcision

@[expose] public section

/-! # Excision and vanishing on the actual open bands -/

namespace WildKnot.Clasp.Ambient
open Topology Set TubeLift TubeLift.Collar
noncomputable section

theorem binary (i : ℕ) : Energy.Binary phases (degree i) :=
  fun _ _ hu hv => ⟨Energy.excision phases (degree i) hu hv⟩

theorem refine_band (i : ℕ) : BandRefinement i := by
  intro j
  let A := bandGoodCover i j
  exact ⟨(A.totalEquiv (degree i)).trans (A.singularEquiv (degree i)).symm⟩

theorem band_zero (i : ℕ) (j : Fin (i+2)) :
    Subsingleton (piece i (band (stage i j))).H₁ :=
  on_band_zero i (refine_band i) j

end
end WildKnot.Clasp.Ambient
