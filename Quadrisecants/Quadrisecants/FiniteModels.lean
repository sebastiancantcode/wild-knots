import Quadrisecants.BoundaryGridSurface
import Quadrisecants.ComplementDuality
import Quadrisecants.LiftedSplitFinite

/-!
# The flat interval argument with finite chain data

No basis for a frontier group or integral duality model for a wild
arc is supplied by the caller. The homological inputs concern open
subsets of the ambient space, together with finitely many words and
triangles at a time for the two sides of the cut.
-/

namespace Quadrisecants.Family
open Set Metric Trace LiftedPaths LiftedSplit SupportDrop BoxBoundary VanKampen
open Wild Local Face Quadrisecants.Complement
noncomputable section
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
  (disk : DiskTheorem (sphere (0:E) 1))

namespace LocalBox

variable {L : Set E} {δ : ℝ} (C : LocalBox L δ)

def FiniteModels : Prop :=
  ∀ (t : Height) (z : C.punctured) (o : C.O) (p : Path (C.radial t z) o),
    let i := basedInside C.D.op C.D.convex C.D.zero_mem C.A.closed ⟨0,C.A.zero_mem⟩ t z p
    let j := FundamentalGroup.map (intoExterior C.D.op C.D.convex C.D.zero_mem
      C.A.closed ⟨0,C.A.zero_mem⟩ C.e t) z
    let ψ := basedOutside C.D.op C.D.convex C.D.zero_mem C.A.closed ⟨0,C.A.zero_mem⟩ C.e t z p
    ∀ X Y Z, Nonempty (Realization (C.φ o) ψ i j X Y Z)

include hd disk

theorem periods_of_finite (model : C.FiniteModels) (o : C.O) (hi : LocallyIndicable (C.Γ o)) :
    Nonempty (KernelPeriods (C.φ o)) := by
  have s := C.A.frontier_connected hd C.D.op C.D.convex ⟨0,C.D.zero_mem⟩ C.D.comp
  obtain ⟨z,hz⟩ := s.nonempty
  let w : C.punctured := ⟨z,hz⟩
  obtain ⟨T,⟨B⟩⟩ := C.free_surface hd disk w
  let t : Height := ⟨1/2,by norm_num,by norm_num⟩
  let _ : PathConnectedSpace ↥C.O := isPathConnected_iff_pathConnectedSpace.mp
    (C.A.path_connected hd C.D.op C.D.convex.isPreconnected ⟨0,C.D.zero_mem⟩)
  let p := PathConnectedSpace.somePath (C.radial t w) o
  exact LiftedSplit.of_finite ((C.local_pushout hd t w).rebase p) B hi (model t w o p)

end LocalBox

include hd disk

theorem box_condition_of_finite {F G : Groups E} (D : Degrees F) (M : MV F G)
    (H : Hurewicz G)
    (ind : ∀ {K : Set E} {r : ℝ} (C : LocalBox K r) (o : C.O), LocallyIndicable (C.Γ o))
    (model : ∀ {K : Set E} {r : ℝ} (C : LocalBox K r), C.FiniteModels) :
    BoxCondition E := by
  intro K r C
  exact C.abelian_of_duality hd (arc_duality C.A D M H hd).some (ind C)
    (fun o => C.periods_of_finite hd disk (model C) o (ind C o))

end
end Quadrisecants.Family
