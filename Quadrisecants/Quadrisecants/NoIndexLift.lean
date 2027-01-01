import Quadrisecants.Window

/-! An argument on the whole frontier would kill the winding. -/

namespace Quadrisecants.Family

open Set Face

variable {d : Base → ℂ} {R : Rect}

theorem Index.no_argument (h : Index d R) (a : Base → ℝ)
    (ca : ContinuousOn a (frontier R.base))
    (ha : ∀ z ∈ frontier R.base, Complex.exp (a z * Complex.I) =
      NormedSpace.normalize (d z)) : False := by
  have t : -R.t ≤ R.t := neg_le_self R.ht.le
  have bot (x) (hx : x ∈ Icc R.l R.r) : (x,-R.t) ∈ frontier R.base := by
    refine ⟨subset_closure ⟨hx,left_mem_Icc.mpr t⟩,?_⟩
    rw [R.interior_base]
    exact fun e => (lt_irrefl _ e.2.1)
  have top (x) (hx : x ∈ Icc R.l R.r) : (x,R.t) ∈ frontier R.base := by
    refine ⟨subset_closure ⟨hx,right_mem_Icc.mpr t⟩,?_⟩
    rw [R.interior_base]
    exact fun e => (lt_irrefl _ e.2.2)
  have left (y) (hy : y ∈ Icc (-R.t) R.t) : (R.l,y) ∈ frontier R.base := by
    refine ⟨subset_closure ⟨left_mem_Icc.mpr R.lr.le,hy⟩,?_⟩
    rw [R.interior_base]
    exact fun e => (lt_irrefl _ e.1.1)
  have right (y) (hy : y ∈ Icc (-R.t) R.t) : (R.r,y) ∈ frontier R.base := by
    refine ⟨subset_closure ⟨right_mem_Icc.mpr R.lr.le,hy⟩,?_⟩
    rw [R.interior_base]
    exact fun e => (lt_irrefl _ e.1.2)
  have lifts : BoundaryLift (phaseOf d) R.l R.r (-R.t) R.t :=
    ⟨fun x => a (x,-R.t),fun x => a (x,R.t),fun y => a (R.l,y),fun y => a (R.r,y),
      ca.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => bot x hx),
      ca.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => top x hx),
      ca.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => left y hy),
      ca.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => right y hy),
      fun x hx => ha _ (bot x hx), fun x hx => ha _ (top x hx),
      fun y hy => ha _ (left y hy), fun y hy => ha _ (right y hy),rfl,rfl,rfl,rfl⟩
  obtain ⟨n,hn,e⟩ := h.wind
  exact mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.two_pi_pos.ne'
    (e.symm.trans (lifts.turn_zero R.lr.le t))

end Quadrisecants.Family

