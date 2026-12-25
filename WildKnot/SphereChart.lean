module

public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# Stereographic coordinates for the punctured three-sphere
-/

namespace WildKnot.SphereChart

local notation "S" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Delete any pole and use stereographic projection in orthonormal coordinates. -/
noncomputable def chart (p : S) : {x : S // x ≠ p} ≃ₜ E := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact (Homeomorph.setCongr (stereographic'_source (n := 3) p).symm).trans
    ((stereographic' 3 p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 3) p)).trans (Homeomorph.Set.univ E)))

end WildKnot.SphereChart
