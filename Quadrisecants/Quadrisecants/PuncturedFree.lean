import Quadrisecants.PuncturedFreeExterior
import Quadrisecants.PuncturedFreeInversion
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Algebra.Group.PUnit

/-!
# Finite punctures in an open disk

For a nonempty set of punctures, the outer annulus embeds as a
free factor on fundamental groups. Invert at one puncture and split
off the remaining exterior punctures along convex strips.
-/

namespace Quadrisecants.PuncturedFree
open Set Metric ContactFree FundamentalGroup
noncomputable section

variable {K : Set ℂ} {r : ℝ}

theorem disk (hf : K.Finite) (hn : K.Nonempty) (sub : K ⊆ ball 0 r) (hr : 0 < r)
    (h1 : r < 1) (i : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ ball 0 1 \ K) :
    IsPathConnected (ball (0 : ℂ) 1 \ K) ∧
      ∀ x, Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) x) := by
  obtain ⟨J, hj, far, d, commute⟩ := invert hf hn sub hr h1
  obtain ⟨path, j, hs⟩ := exterior hj ((one_lt_inv₀ hr).mpr h1) far
    (subset_univ _) (subset_univ _) isOpen_univ convex_univ
  let _ := isPathConnected_iff_pathConnectedSpace.mp path
  refine ⟨isPathConnected_iff_pathConnectedSpace.mpr d.pathConnectedSpace, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := (annulus_inv hr).surjective x
  exact Adjoins.of_homeo (ContinuousMap.inclusion j) (ContinuousMap.inclusion i)
    (annulus_inv hr) d (fun z => Subtype.ext (commute z _ rfl).symm) y (hs y)

theorem boundary (hf : K.Finite) (hn : K.Nonempty) (sub : K ⊆ ball 0 r) (hr : 0 < r)
    (h1 : r < 1) (i : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ ball 0 1 \ K)
    (x : ↥(ball (0 : ℂ) 1 \ closedBall 0 r)) :
    Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) x) :=
  (disk hf hn sub hr h1 i).2 x

private theorem free_of_adjoins {B : Type} [Group B] {i : PUnit →* B} (h : Adjoins i) :
    ∃ T : Type, Nonempty (B ≃* FreeGroup T) := by
  obtain ⟨T, v, hv⟩ := h
  refine ⟨T, ⟨equivalence v ?_⟩⟩
  intro C _ g
  obtain ⟨f, ⟨_, hv'⟩, hf⟩ := hv (1 : PUnit →* C) g
  refine ⟨f, hv', fun F hF => hf F ⟨?_, hF⟩⟩
  exact MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]

/-- No basepoint choice is required. -/
theorem free (hf : K.Finite) (sub : K ⊆ ball 0 1)
    (x : ↥(ball (0 : ℂ) 1 \ K)) :
    ∃ T : Type, Nonempty (FundamentalGroup _ x ≃* FreeGroup T) := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · revert x
    rw [sdiff_empty]
    intro x
    let _ := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    apply free_of_adjoins (i := 1)
    exact Adjoins.of_bijective ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  obtain ⟨r, hr, small⟩ := exists_pos_lt_subset_ball zero_lt_one hf.isClosed sub
  have i : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ ball 0 1 \ K :=
    sdiff_subset_sdiff_right (small.trans ball_subset_closedBall)
  obtain ⟨path, step⟩ := disk hf hn small hr.1 hr.2 i
  obtain ⟨e⟩ := annulus hr.1.le hr.2
  let y := e.symm 1
  let _ := isPathConnected_iff_pathConnectedSpace.mp path
  let d := fundamentalGroupMulEquivOfPathConnected (ContinuousMap.inclusion i y) x
  obtain ⟨T, ⟨f⟩⟩ := free_of_adjoins ((step y).comp (Adjoins.of_cyclic 1 (cyclic e y)))
  exact ⟨T, ⟨d.symm.trans f⟩⟩

end
end Quadrisecants.PuncturedFree
