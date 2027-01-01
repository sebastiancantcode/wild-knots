import Quadrisecants.PuncturedFreeStep
import Quadrisecants.PuncturedFreeSeparate
import Mathlib.Data.Set.Card

/-!
# The annular factor for a finite set of exterior points

Remove one extreme point and keep the half of the cut containing
the whole central closed disk. Adding back the other side adjoins
one free generator.
-/

namespace Quadrisecants.PuncturedFree
open Set Metric ContactFree

theorem exterior {K U : Set ℂ} {t : ℝ} (hf : K.Finite) (ht : 1 < t) (far : ∀ x ∈ K, t < ‖x‖)
    (sub : K ⊆ U) (inside : closedBall (0 : ℂ) t ⊆ U) (op : IsOpen U) (cv : Convex ℝ U) :
    IsPathConnected (U \ (closedBall (0 : ℂ) 1 ∪ K)) ∧
    ∃ i : ball (0 : ℂ) t \ closedBall 0 1 ⊆ U \ (closedBall 0 1 ∪ K),
      ∀ x, Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) x) := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · rw [union_empty]
    have h := annulus_step zero_le_one ht cv (ball_subset_closedBall.trans inside)
    exact ⟨h.1, _, h.2⟩
  obtain ⟨p, hp, A, V, oa, ov, ca, cv', cov, meet, np, mp, left, dis⟩ :=
    separate hf hn (zero_le_one.trans ht.le) far sub inside op cv
  have fi : (K \ {p}).Finite := hf.sdiff
  obtain ⟨path, i, hi⟩ := exterior (K := K \ {p}) (U := A) fi ht (fun _ h => far _ h.1)
    (subset_union_right.trans left) (subset_union_left.trans left) oa ca
  have small : closedBall (0 : ℂ) 1 ∪ (K \ {p}) ⊆ closedBall 0 t ∪ (K \ {p}) :=
    union_subset_union_left _ (closedBall_subset_closedBall ht.le)
  obtain ⟨path', j, hj⟩ := split oa ov ca cv' cov meet np mp
    (isClosed_closedBall.union fi.isClosed) (Disjoint.mono_left small dis) path
  have eq : closedBall (0 : ℂ) 1 ∪ K = insert p (closedBall 0 1 ∪ (K \ {p})) := by
    ext z
    simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases hz : z = p
    · simp [hz, hp]
    · simp [hz]
  rw [eq]
  refine ⟨path', i.trans j, fun x => ?_⟩
  exact Adjoins.map_comp (f := ContinuousMap.inclusion i) (g := ContinuousMap.inclusion j)
    (hj _) (hi x)
termination_by K.ncard
decreasing_by exact ncard_sdiff_singleton_lt_of_mem hp hf

end Quadrisecants.PuncturedFree
