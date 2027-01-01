import Quadrisecants.ConeFacesBasis
import Quadrisecants.TailFace

/-! An arbitrarily small convex open box adapted to a single pair of
strictly separated caps. Its closure remains in the requested open set. -/

namespace Quadrisecants.Family.Patch
open Set Metric
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L U V : Set E} {w : Window K} (P : Patch w L U)

theorem faces_compact (hd : Module.finrank ℝ E = 3) (h : E →ₗ[ℝ] ℝ)
    (lo : ∀ v : P.R.base, h (P.mapPoint (v.val, -P.η)) < 0)
    (hi : ∀ v : P.R.base, 0 < h (P.mapPoint (v.val, P.η)))
    (op : IsOpen V) (hv : (0 : E) ∈ V) :
    ∃ B : Set E, IsOpen B ∧ 0 ∈ B ∧ Convex ℝ B ∧ closure B ⊆ V ∧
      IsCompact (closure B) ∧ Nonempty (P.Faces B) := by
  let _ : CompactSpace P.R.base := isCompact_iff_compactSpace.mp P.R.compact
  have cap (t : ℝ) (ht : t ∈ Icc (-P.η) P.η) :
      Continuous (fun v : P.R.base => P.mapPoint (v.val, t)) :=
    P.cont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun v => ⟨v.property, ht⟩)
  have he := (neg_lt_self P.height.1).le
  obtain ⟨z, t, ht, bounds⟩ := ConeFaces.heights hd h
    (cap _ (left_mem_Icc.mpr he)) (cap _ (right_mem_Icc.mpr he)) lo hi
  have cz : Continuous z := z.toLinearMap.continuous_of_finiteDimensional
  have ci : Continuous z.symm := z.symm.toLinearMap.continuous_of_finiteDimensional
  have nh : z.symm ⁻¹' V ∈ 𝓝 (0 : Fin 3 → ℝ) :=
    (op.preimage ci).mem_nhds (by rwa [mem_preimage, map_zero])
  obtain ⟨r, hr, small⟩ := nhds_basis_closedBall.mem_iff.mp nh
  let a := min t r
  have ha : 0 < a := lt_min ht hr
  let B := z ⁻¹' ball 0 a
  have comp := (isCompact_closedBall (0 : Fin 3 → ℝ) r).image ci
  have sub : closure B ⊆ z.symm '' closedBall 0 r := by
    refine closure_minimal ?_ comp.isClosed
    intro x hx
    exact ⟨z x, mem_closedBall.mpr ((mem_ball.mp hx).le.trans (min_le_right t r)),
      z.symm_apply_apply x⟩
  refine ⟨B, isOpen_ball.preimage cz, ?_, (convex_ball _ _).linear_preimage z.toLinearMap,
    sub.trans (image_subset_iff.mpr small), comp.of_isClosed_subset isClosed_closure sub, ?_⟩
  · exact show z 0 ∈ ball 0 a by rw [map_zero]; exact mem_ball_self ha
  · refine ⟨⟨fun i => (LinearMap.proj i).comp z.toLinearMap, fun _ => a, fun _ => ha,
      ?_, ?_, ?_⟩⟩
    · intro x
      change z x ∈ ball 0 a ↔ ∀ i, |z x i| < a
      simp only [mem_ball, dist_zero_right, pi_norm_lt_iff ha, Real.norm_eq_abs]
    · exact fun i v => (bounds i v).1.trans_le (neg_le_neg (min_le_left t r))
    · exact fun i v => (min_le_left t r).trans_lt (bounds i v).2

/-- One linear functional strictly separating the two caps from zero
suffices for a bounded open box with the six required face inequalities. -/
theorem faces_of_height (hd : Module.finrank ℝ E = 3) (h : E →ₗ[ℝ] ℝ)
    (lo : ∀ v : P.R.base, h (P.mapPoint (v.val, -P.η)) < 0)
    (hi : ∀ v : P.R.base, 0 < h (P.mapPoint (v.val, P.η)))
    (op : IsOpen V) (hv : (0 : E) ∈ V) :
    ∃ B : Set E, IsOpen B ∧ 0 ∈ B ∧ B ⊆ V ∧ Bornology.IsBounded B ∧
      Nonempty (P.Faces B) := by
  obtain ⟨B, hB, h0, _, sub, comp, faces⟩ := P.faces_compact hd h lo hi op hv
  exact ⟨B, hB, h0, subset_closure.trans sub, comp.isBounded.subset subset_closure, faces⟩

end
end Quadrisecants.Family.Patch
