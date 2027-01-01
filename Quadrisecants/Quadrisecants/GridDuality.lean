import Quadrisecants.GridPolygonStages
import Quadrisecants.GridPolygonSurjective
import Quadrisecants.GridSpaceConvex
import Quadrisecants.MeshMV
import Quadrisecants.ComplementPullDegrees
import Quadrisecants.ComplementPullMV
import Quadrisecants.ComplementPullLoops
import Quadrisecants.PolygonGroupComparison

/-! Integral duality for compact arcs via the dyadic complex
and polygonal representatives of loops on open subsets of three-space. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set Family Quadrisecants.Complement
noncomputable section

theorem dimension : Module.finrank ℝ Space = 3 := by
  change Module.finrank ℝ (Fin 3 → ℝ) = 3
  rw [Module.finrank_pi,Fintype.card_fin]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def coordinates (hd : Module.finrank ℝ E = 3) : E ≃L[ℝ] Space :=
  (LinearEquiv.ofFinrankEq E Space (hd.trans dimension.symm)).toContinuousLinearEquiv

open Polygon

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] {L : Set Y}

theorem duality_of_detection (hd : Module.finrank ℝ Y = 3) (A : ParamArc L)
    (detect : ∀ {U : Set Space}, IsOpen U → Detects U) :
    Nonempty (ArcDuality A) := by
  let e := coordinates hd
  let f : ∀ {U : Set Space}, IsOpen U → G.groups.H U →+ P.groups.H U := fun {_} _ => forward _
  have inj {U : Set Space} (op : IsOpen U) : Function.Injective (f op) :=
    lift_injective (detect op)
  have bij {U : Set Space} (op : IsOpen U) : Function.Bijective (f op) :=
    ⟨inj op,lift_surjective (fun hc => Polygon.surjective op hc)⟩
  let h := PolygonGroup.transfer G.groups f bij (fun _ _ s x => (forward_natural s x).symm)
  let mv := complex.mv (PolygonGroup.transfer_point_zero G.groups f inj dimension)
    (PolygonGroup.transfer_convex_zero G.groups f inj) (fun _ cv => dyadic.convex_two cv)
  exact arc_duality A ((dyadic.degrees dyadic.injective_boundary).pull e)
    (mv.pull e) (h.pull e) hd

end
end Quadrisecants.LiftedSplit.Grid
