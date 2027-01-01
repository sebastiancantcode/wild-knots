import Quadrisecants.BoxHeight
import Quadrisecants.BoxRational
import Quadrisecants.AbelianImage
import Quadrisecants.ConeContractsOpen
import Quadrisecants.ConePatchPaths

/-!
# Local loop images in the round inner ball

All charts, nullhomotopies, tail cuts and common neighborhoods have now
been constructed. The remaining inputs concern the ambient group, the
lift on its kernel, and the homology of complements of compact arcs.
-/

namespace Quadrisecants.Family.LocalBox
open Set Metric Trace Projective LiftedPaths SupportDrop TailEvaluation Patch.Faces Patch.Moving
noncomputable section
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {δ : ℝ}
    (C : LocalBox L δ)

abbrev U := ball (0:E) C.R
abbrev inner := ball (0:E) C.D.r
abbrev O := C.D.B \ L
abbrev W : Set ↥C.O := Subtype.val ⁻¹' C.inner
abbrev target := C.U \ L
abbrev e : C.O ⊆ C.target := box_sub C.D.sub
abbrev φ (o : C.O) := ambient C.e o
abbrev Γ (o : C.O) := FundamentalGroup ↥C.target (ContinuousMap.inclusion C.e o)

theorem inner_sub : C.inner ⊆ C.D.B := ball_subset_closedBall.trans C.D.inner

theorem inclusion : C.inner \ L ⊆ C.target := box_sub C.D.ball_sub

variable [FiniteDimensional ℝ E]

theorem kills (hd : Module.finrank ℝ E = 3) (D : RationalEvaluations C.A)
    (o : C.O) (ho : o ∈ C.W) (ind : LocallyIndicable (C.Γ o))
    (lift : KernelPeriods (C.φ o))
    (hit : C.A.a < C.A.p → ∃ h : C.Γ o →* Multiplicative ℤ,
      ∃ g ∈ loopImage ho, (h (C.φ o g)).toAdd = 1) :
    KillsNullHomology ho (C.φ o) := by
  have op : IsOpen C.O := C.D.op.sdiff C.A.closed
  have ow : IsOpen C.W := isOpen_ball.preimage continuous_subtype_val
  let _ : PathConnectedSpace ↥C.O := isPathConnected_iff_pathConnectedSpace.mp
    (C.A.path_connected hd C.D.op C.D.convex.isPreconnected ⟨0,C.D.zero_mem⟩)
  let _ : LocallyPathConnectedSpace ↥C.O := op.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (C.D.patch.Domain C.O) :=
    (C.D.moving.open_source C.D.sub_ball op).locallyPathConnectedSpace
  obtain ⟨V,⟨F⟩,ov,cv⟩ := BasedFrame.open_cover op o
  let P := C.D.patch.presentation_of_kernel F o C.e C.A.closed ov cv lift
  have hr : C.A.k C.A.b ∉ C.U := fun h => C.last (ball_subset_closedBall h)
  let b : C.A.exterior C.D.B := ⟨C.A.b,right_mem_Icc.mpr (C.A.base.1.trans C.A.base.2),
    fun h => hr (C.D.sub h)⟩
  rcases C.first with ep | ⟨lt,hl⟩
  · exact kills_of_trivial ho (C.φ o) (C.D.moving.endpoint_of_tails C.D.unmarked C.D.coord
      C.D.sub_ball F C.D.faces C.A C.D.sub ov cv C.D.op ind ow ho C.D.free (D.D C.whole o)
      P ep (b := b) rfl hr (D.injective C.whole o b) (fun j => C.restricts D o j.val))
  have ha : C.A.k C.A.a ∉ C.U := fun h => hl (ball_subset_closedBall h)
  let a : C.A.exterior C.D.B := ⟨C.A.a,left_mem_Icc.mpr (C.A.base.1.trans C.A.base.2),
    fun h => ha (C.D.sub h)⟩
  obtain ⟨h,hunit⟩ := hit lt
  exact kills_of_height ho (C.φ o) h (C.D.moving.interior_of_tails C.D.unmarked C.D.coord
    C.D.sub_ball F C.D.faces C.A C.D.sub ov cv C.D.op ind ow ho C.D.free (D.D C.whole o)
    P (a := a) (b := b) rfl rfl ⟨ha,hr⟩ (D.injective C.whole o a)
    (fun j => C.restricts D o j.val) h hunit).1

theorem abelian (hd : Module.finrank ℝ E = 3) (D : RationalEvaluations C.A)
    (ind : ∀ o : C.O, LocallyIndicable (C.Γ o))
    (lift : ∀ o : C.O, Nonempty (KernelPeriods (C.φ o)))
    (I : IntegralEvaluations C.A) :
    AbelianIn C.inclusion := by
  apply abelian_of_relative C.inner_sub C.D.sub
  intro o ho
  exact C.kills hd D o ho (ind o) (lift o).some (fun ha => C.height I ha C.e ho)

end
end Quadrisecants.Family.LocalBox
