import Quadrisecants.BoxHeightEvaluation
import Quadrisecants.LocalBox
import Quadrisecants.AbelianImage
import Quadrisecants.SlideImages

/-!
# Unit height on the local loop image

The smaller round neighborhood sits inside the secant box. Its central
class maps to a unit for the outer ball's height. We factor that loop
through the box, keeping the original basepoint.
-/

namespace Quadrisecants.Family.LocalBox
open Set Metric Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {δ : ℝ}

theorem height (C : LocalBox L δ) (I : IntegralEvaluations C.A) (ha : C.A.a < C.A.p)
    (e : C.D.B \ L ⊆ ball (0 : E) C.R \ L) {o : ↥(C.D.B \ L)}
    (ho : o ∈ Subtype.val ⁻¹' ball (0 : E) C.D.r) :
    ∃ h : FundamentalGroup ↥(ball (0 : E) C.R \ L) ((ContinuousMap.inclusion e) o) →*
        Multiplicative ℤ,
      ∃ g ∈ loopImage ho, (h (Patch.Moving.ambient e o g)).toAdd = 1 := by
  have ea := (C.first.resolve_left (ne_of_gt ha)).2
  let a : C.A.exterior (ball (0 : E) C.R) :=
    ⟨C.A.a, ⟨le_rfl, ha.le.trans C.right.le⟩, fun h => ea (ball_subset_closedBall h)⟩
  let b : C.A.exterior (ball (0 : E) C.R) :=
    ⟨C.A.b, ⟨ha.le.trans C.right.le, le_rfl⟩, fun h => C.last (ball_subset_closedBall h)⟩
  let x : ↥(ball (0 : E) C.D.r \ L) := ⟨o.val, ho, o.property.2⟩
  obtain ⟨h, u, hu⟩ := I.unit isOpen_ball (convex_ball _ _) isOpen_ball (convex_ball _ _)
    C.D.ball_sub (mem_ball_self C.D.pos) x a b ha.le C.right.le
  let j := ContinuousMap.inclusion
    (sdiff_subset_sdiff_left (t := L) (ball_subset_closedBall.trans C.D.inner))
  let g : FundamentalGroup ↥(C.D.B \ L) o := FundamentalGroup.map j x u
  refine ⟨h, g, (loopImage_iff ho g).mpr ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
    exact ⟨p.map j.continuous, fun t => (p t).property.1,
      (Path.Homotopic.Quotient.mk_map p j).trans
        (congrArg (fun v => Path.Homotopic.Quotient.map v j) hp)⟩
  · change (h (FundamentalGroup.map ((ContinuousMap.inclusion e).comp j) x u)).toAdd = 1 at hu
    rw [fundamental_comp] at hu
    exact hu

end Quadrisecants.Family.LocalBox
