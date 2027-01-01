import Quadrisecants.FiniteSeamBase
import Quadrisecants.LiftedSplitDiagramRealize

/-! Finite models for all four maps in the local box pushout. -/
namespace Quadrisecants.Family.LocalBox
open Set Metric VanKampen BoxBoundary FundamentalGroup LiftedSplit.Grid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} {δ : ℝ} (C : LocalBox L δ)

set_option maxHeartbeats 2000000 in
theorem finite_models (hd : Module.finrank ℝ E = 3) : C.FiniteModels := by
  intro t z o p i j ψ X Y Z
  let e := coordinates hd
  exact Twist.LoopModel.realize_equiv (i := i) (j := j) (ψ := ψ) (φ := C.φ o)
    e C.outside_cover C.e inter_subset_left
    (C.seam t z) (C.rebaseInside t z p) (MonoidHom.id _) (induced (C.seam t) z)
    (C.rebaseAmbient t z p) (C.rebase_seam t z p) (C.seam_outside t z)
    (C.rebase_inclusion t z p) (fun _ => rfl)
    (C.D.op.sdiff C.A.closed) C.outside_open
    (C.A.path_connected hd isOpen_ball (convex_ball _ _).isPreconnected
      ⟨0,mem_ball_self C.pos⟩) (C.seam_connected hd) (C.exhausts hd e) X Y Z

end
end Quadrisecants.Family.LocalBox
