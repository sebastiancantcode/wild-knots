import Quadrisecants.GridDuality
import Quadrisecants.GridPolygonInjective
import Quadrisecants.VanKampenCollarApply

/-!
# Integral Alexander duality for embedded arcs in dimension three

For arbitrary embedded compact arcs this constructs natural integral
evaluations of based loops on the exterior parameter set. No smoothness,
local flatness, finite contact or homological hypotheses on the arc enter.
-/
namespace Quadrisecants.Family.ParamArc
open Set LiftedSplit.Grid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} (A : ParamArc L)

theorem duality (hd : Module.finrank ℝ E = 3) : Nonempty (ArcDuality A) :=
  duality_of_detection hd A fun op => Polygon.injective op

include A in
theorem acyclic (hd : Module.finrank ℝ E = 3) (x : ↥(univ \ L)) :
    Subsingleton (Group.Abelianization (FundamentalGroup ↥(univ \ L) x)) :=
  (A.duality hd).some.acyclic_univ x

end
end Quadrisecants.Family.ParamArc
