import Quadrisecants.FiniteSeam

/-! Compatibility of the overlap and ambient maps with rebasing. -/
namespace Quadrisecants.Family.LocalBox
open Set Metric VanKampen BoxBoundary FundamentalGroup LiftedSplit.Grid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {δ : ℝ} (C : LocalBox L δ)
    (t : Height) (z : C.punctured) {o : C.O} (p : Path (C.radial t z) o)

abbrev rebaseInside := (fundamentalGroupMulEquivOfPath p).symm.toMonoidHom

abbrev rebaseAmbient :=
  (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion C.e).continuous)).toMonoidHom

theorem rebase_seam (s : FundamentalGroup C.punctured z) :
    FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (C.seam t z)
        (induced (C.seam t) z s) =
      C.rebaseInside t z p (basedInside C.D.op C.D.convex C.D.zero_mem
        C.A.closed ⟨0,C.A.zero_mem⟩ t z p s) :=
  (C.seam_inside t z s).trans ((fundamentalGroupMulEquivOfPath p).symm_apply_apply _).symm

theorem rebase_inclusion (g : FundamentalGroup C.O o) :
    C.rebaseAmbient t z p (FundamentalGroup.map (ContinuousMap.inclusion C.e)
      (C.radial t z) (C.rebaseInside t z p g)) = C.φ o g :=
  (map_conj (ContinuousMap.inclusion C.e) p _).trans
    (congrArg (C.φ o) ((fundamentalGroupMulEquivOfPath p).apply_symm_apply g))

end
end Quadrisecants.Family.LocalBox
