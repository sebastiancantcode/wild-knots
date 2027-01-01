import Quadrisecants.Window
import Quadrisecants.TurnNeg

/-! Reversing the two views negates the angular difference and preserves
the turn around the oriented rectangle. -/

namespace Quadrisecants.Family

open Set Face NormedSpace

variable {d : Base → ℂ} {R : Rect}

private theorem boundary_edge (hi : Index d R) {a b : ℝ} (f : ℝ → Base)
    (hf : Continuous f) (hs : MapsTo f (Icc a b) R.base)
    (hb : ∀ t ∈ Icc a b, f t ∉ interior R.base) :
    Edge (fun t ↦ NormedSpace.normalize (d (f t))) a b := by
  have hc := hi.cont.comp hf.continuousOn hs
  have hn (t) (ht : t ∈ Icc a b) : d (f t) ≠ 0 :=
    fun he ↦ hb t ht (hi.inside _ (hs ht) he)
  exact ⟨(hc.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hn t ht)).smul hc,
    fun t ht ↦ norm_normalize (hn t ht)⟩

/-- The phase on each of the four sides is a continuous unit-valued path. -/
theorem Index.edges (hi : Index d R) :
    Edge (fun x ↦ phaseOf d x (-R.t)) R.l R.r ∧
    Edge (fun x ↦ phaseOf d x R.t) R.l R.r ∧
    Edge (phaseOf d R.l) (-R.t) R.t ∧ Edge (phaseOf d R.r) (-R.t) R.t := by
  have ht : -R.t ≤ R.t := (neg_nonpos.mpr R.ht.le).trans R.ht.le
  refine ⟨boundary_edge hi (fun x ↦ (x, -R.t)) (continuous_id.prodMk continuous_const)
      (fun _ hx ↦ ⟨hx, left_mem_Icc.mpr ht⟩) ?_,
    boundary_edge hi (fun x ↦ (x, R.t)) (continuous_id.prodMk continuous_const)
      (fun _ hx ↦ ⟨hx, right_mem_Icc.mpr ht⟩) ?_,
    boundary_edge hi (fun y ↦ (R.l, y)) (continuous_const.prodMk continuous_id)
      (fun _ hy ↦ ⟨left_mem_Icc.mpr R.lr.le, hy⟩) ?_,
    boundary_edge hi (fun y ↦ (R.r, y)) (continuous_const.prodMk continuous_id)
      (fun _ hy ↦ ⟨right_mem_Icc.mpr R.lr.le, hy⟩) ?_⟩
  all_goals simp [Rect.interior_base]

theorem Index.swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {H : Chart E} {D : Set Base} {p q : View H K D}
    (hi : Index (diff p q) R) : Index (diff q p) R := by
  have neg : diff q p = fun i ↦ -diff p q i := by
    funext i
    rw [diff, diff, neg_sub]
  obtain ⟨hB, hT, hL, hR⟩ := hi.edges
  obtain ⟨n, hn, hw⟩ := hi.wind
  rw [neg]
  refine ⟨hi.cont.neg, fun i h he ↦ hi.inside i h (neg_eq_zero.mp he), n, hn, ?_⟩
  have ht : -R.t ≤ R.t := (neg_nonpos.mpr R.ht.le).trans R.ht.le
  have eq : phaseOf (fun i ↦ -diff p q i) = fun x t ↦ -phaseOf (diff p q) x t := by
    funext x t
    exact normalize_neg _
  rw [eq, turn_neg R.lr.le ht hB hT hL hR, hw]

end Quadrisecants.Family
