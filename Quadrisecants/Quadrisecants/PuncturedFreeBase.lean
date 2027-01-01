import Quadrisecants.PuncturedFreeRadial
import Quadrisecants.ContactFreeCollar

/-! A centered annulus is a homotopy model for an open convex
outer region with the same closed disk removed. -/

namespace Quadrisecants.PuncturedFree
open Set Metric VanKampen ContactFree
open scoped ContinuousMap
noncomputable section

variable {U : Set ℂ} {p : ℂ} {a t : ℝ}

theorem punctured (op : IsOpen U) (cv : Convex ℝ U) (hp : p ∈ U) :
    Nonempty (↥(U \ {p}) ≃ₕ Circle) := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hp)
  let S : Shell U p 0 := ⟨cv, le_rfl, r, hr, sphere_subset_closedBall.trans sub⟩
  have h := S.equiv
  rw [closedBall_zero] at h
  exact ⟨h⟩

theorem annulus (ha : 0 ≤ a) (ht : a < t) :
    Nonempty (↥(ball (0 : ℂ) t \ closedBall 0 a) ≃ₕ Circle) := by
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  let S : Shell (ball (0 : ℂ) t) 0 a :=
    ⟨convex_ball _ _, ha, r, hr, fun _ hx => mem_ball.mpr ((mem_sphere.mp hx).trans_lt hrt)⟩
  exact ⟨S.equiv⟩

theorem annulus_step (ha : 0 ≤ a) (ht : a < t) (cv : Convex ℝ U)
    (sub : ball (0 : ℂ) t ⊆ U) :
    IsPathConnected (U \ closedBall 0 a) ∧
    ∀ x : ↥(ball (0 : ℂ) t \ closedBall 0 a),
      Adjoins (FundamentalGroup.map (ContinuousMap.inclusion
        (sdiff_subset_sdiff_left (t := closedBall 0 a) sub)) x) := by
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  let S : Shell (ball (0 : ℂ) t) 0 a :=
    ⟨convex_ball _ _, ha, r, hr, fun _ hx => mem_ball.mpr ((mem_sphere.mp hx).trans_lt hrt)⟩
  let T : Shell U 0 a := ⟨cv, ha, r, hr, S.inside.trans sub⟩
  let i := ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := closedBall (0 : ℂ) a) sub)
  refine ⟨connected T.equiv, fun x => ?_⟩
  refine Adjoins.of_square (MulEquiv.refl _) (induced T.equiv (i x)).symm ?_
    (Adjoins.of_homotopyEquiv S.equiv x)
  intro g
  apply (induced T.equiv (i x)).injective
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind
  rfl

end
end Quadrisecants.PuncturedFree
