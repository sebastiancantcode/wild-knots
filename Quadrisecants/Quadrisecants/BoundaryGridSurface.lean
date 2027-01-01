import Quadrisecants.BoundaryGridSphere
import Quadrisecants.BoundaryGridExhaustion
import Quadrisecants.ContactFreeHoled
import Quadrisecants.SurfaceCondition
import Quadrisecants.PlaneContactBox

/-! The fundamental group of the punctured frontier is free. -/
namespace Quadrisecants.BoundaryGrid
open Set
universe u

/-- A compact obstacle with path connected complement in a charted
two-sphere. No regularity of the obstacle itself is required. -/
theorem complement_free {S : Type u} [MetricSpace S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] {K : Set S}
    (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (h : Face.DiskTheorem S) (hk : IsCompact K) (ne : K.Nonempty)
    (pc : IsPathConnected Kᶜ) (o : ↥Kᶜ) :
    ∃ T : Type u, Nonempty (FundamentalGroup ↥Kᶜ o ≃* FreeGroup T) := by
  obtain ⟨q⟩ := sequence charts h hk ne pc o
  exact q.free (fun n => (q.step n).holed)

end Quadrisecants.BoundaryGrid

namespace Quadrisecants.Family
open Set Metric BoundaryGrid

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K B : Set E} {δ : ℝ}

theorem ParamArc.frontier_free (A : ParamArc K) (hd : Module.finrank ℝ E = 3)
    (h : Face.DiskTheorem (sphere (0:E) 1))
    (op : IsOpen B) (cv : Convex ℝ B) (ne : B.Nonempty) (co : IsCompact (closure B))
    (hit : (K ∩ frontier B).Nonempty) (x : ↥(frontier B \ K)) :
    ∃ T : Type u, Nonempty (FundamentalGroup ↥(frontier B \ K) x ≃* FreeGroup T) := by
  obtain ⟨Q,hQ,hne,⟨e⟩⟩ := frontier_model op cv ne co A.closed hit
  refine frontier_free_of_model (A.frontier_connected hd op cv ne co) e ?_ x
  intro pc o
  let _ := Face.sphere_locally_path_connected hd
  let _ := sphere_pc hd
  exact complement_free (Face.sphere_puncture hd) h hQ hne pc o

theorem LocalBox.free_surface (C : LocalBox K δ) (hd : Module.finrank ℝ E = 3)
    (h : Face.DiskTheorem (sphere (0:E) 1)) : C.FreeSurface :=
  C.A.frontier_free hd h C.D.op C.D.convex ⟨0,C.D.zero_mem⟩ C.D.comp C.frontier_nonempty

end Quadrisecants.Family
