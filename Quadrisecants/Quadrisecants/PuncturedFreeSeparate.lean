import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Splitting off one puncture

A point of maximal norm has a strict supporting functional against
all remaining punctures and the central closed disk. Two nearby levels
cut out a convex strip disjoint from the deleted set.
-/

namespace Quadrisecants.PuncturedFree
open Set Metric

variable {K U : Set ℂ} {t : ℝ}

theorem separate (hf : K.Finite) (hn : K.Nonempty) (ht : 0 ≤ t)
    (far : ∀ x ∈ K, t < ‖x‖) (sub : K ⊆ U) (inside : closedBall (0 : ℂ) t ⊆ U)
    (op : IsOpen U) (cv : Convex ℝ U) :
    ∃ p ∈ K, ∃ A V : Set ℂ, IsOpen A ∧ IsOpen V ∧ Convex ℝ A ∧ Convex ℝ V ∧
      A ∪ V = U ∧ (A ∩ V).Nonempty ∧ p ∉ A ∧ p ∈ V ∧
      closedBall (0 : ℂ) t ∪ (K \ {p}) ⊆ A ∧
      Disjoint (closedBall (0 : ℂ) t ∪ (K \ {p})) V := by
  obtain ⟨p, hp, maxp⟩ := hf.isCompact.exists_isMaxOn hn continuous_norm.continuousOn
  let C := closedBall (0 : ℂ) t ∪ (K \ {p})
  have h0 : (0 : ℂ) ∈ C := Or.inl (mem_closedBall_self ht)
  have hc : IsCompact C := (isCompact_closedBall _ _).union (hf.sdiff (t := {p})).isCompact
  let f := innerSL ℝ p
  have sep (x : ℂ) (hx : x ∈ C) : f x < f p := by
    have small : ‖x‖ ≤ ‖p‖ ∧ x ≠ p := by
      rcases hx with hx | hx
      · have h := (mem_closedBall_zero_iff.mp hx).trans_lt (far p hp)
        exact ⟨h.le, fun e => h.ne (congrArg norm e)⟩
      · exact ⟨maxp hx.1, hx.2⟩
    have ne : 0 < ‖p - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr small.2.symm))
    rw [norm_sub_sq_real] at ne
    unfold f
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    linarith only [ne, pow_le_pow_left₀ (norm_nonneg x) small.1 2]
  obtain ⟨y, hy, my⟩ := hc.exists_isMaxOn ⟨0, h0⟩ f.continuous.continuousOn
  obtain ⟨a, hya, hap⟩ := exists_between (sep y hy)
  obtain ⟨b, hab, hbp⟩ := exists_between hap
  let A := U ∩ {z | f z < b}
  let V := U ∩ {z | a < f z}
  have zero : f 0 < a := (my h0).trans_lt hya
  refine ⟨p, hp, A, V, op.inter (isOpen_lt f.continuous continuous_const),
    op.inter (isOpen_lt continuous_const f.continuous),
    cv.inter (convex_halfSpace_lt f.toLinearMap.isLinear b),
    cv.inter (convex_halfSpace_gt f.toLinearMap.isLinear a),
    ?_, ?_, fun h => hbp.asymm h.2, ⟨sub hp, hap⟩, ?_, ?_⟩
  · exact Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      (fun z hz => (lt_or_ge (f z) b).elim (fun h => Or.inl ⟨hz, h⟩)
        (fun h => Or.inr ⟨hz, hab.trans_le h⟩))
  · obtain ⟨s, has, hsb⟩ := exists_between hab
    obtain ⟨z, hz, he⟩ := cv.isPreconnected.intermediate_value
      (inside (mem_closedBall_self ht)) (sub hp) f.continuous.continuousOn
      (show s ∈ Icc (f 0) (f p) from ⟨(zero.trans has).le, (hsb.trans hbp).le⟩)
    exact ⟨z, ⟨hz, he.trans_lt hsb⟩, hz, has.trans_eq he.symm⟩
  · intro z hz
    exact ⟨hz.elim (fun h => inside h) (fun h => sub h.1), ((my hz).trans_lt hya).trans hab⟩
  · exact disjoint_left.mpr fun _ hz hv => ((my hz).trans_lt hya).asymm hv.2

end Quadrisecants.PuncturedFree
