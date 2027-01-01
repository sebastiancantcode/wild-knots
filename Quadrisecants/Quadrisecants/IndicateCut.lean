import Quadrisecants.IndicateGrid
import Quadrisecants.ConePatchPaths
import Quadrisecants.GridDuality

/-! The finite cubical criterion applies to a ball with a compact arc
removed, provided the arc reaches the exterior of the open ball. -/
namespace Quadrisecants.Indicate
open Set Metric Family SupportDrop Complement.Hurewicz LiftedSplit.Grid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Set E}

theorem of_cut (hd : Module.finrank ℝ E = 3) (ind : GridCriterion) (A : ParamArc L)
    {R : ℝ} (pos : 0 < R) (out : ∃ p ∈ L, p ∉ ball 0 R) (o : ↥(ball (0:E) R \ L)) :
    LocallyIndicable (FundamentalGroup _ o) := by
  let e := coordinates hd
  let V := ball (0:E) R \ L
  have pc : IsPathConnected V :=
    A.path_connected hd isOpen_ball (convex_ball _ _).isPreconnected ⟨0,mem_ball_self pos⟩
  have cl : IsPreconnected L := by
    rw [← A.image]
    exact isPreconnected_Icc.image _ A.cont
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  have hc := isPathConnected_iff_pathConnectedSpace.mpr (chart e V).pathConnectedSpace
  obtain ⟨p,pl,po⟩ := out
  have ex := Twist.exhausts_cut hd pos e A.closed cl pl po
  exact (of_grid ind ex hc (chart e V o)).of_injective
    (i := (loops e o).toMonoidHom) (loops e o).injective

end
end Quadrisecants.Indicate
