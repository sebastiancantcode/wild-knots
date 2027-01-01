import Quadrisecants.NoIndexLift
import Quadrisecants.SpinEquator
import Quadrisecants.CapPhase

/-!
# The obstruction on the boundary of a three-dimensional box

The first coordinate of a nonzero eigenvector does not vanish in the
upper half. The second does not vanish in the lower half. Taking their
quotient on the equator would supply an argument for the planar phase.
-/

namespace Quadrisecants.Family
open Set

variable {R : Rect} {d : Base → ℂ} {η : ℝ}

theorem Index.edge_ne (h : Index d R) (he : 0 < η)
    (x : frontier (R.box η)) : (d x.val.1,x.val.2) ≠ 0 := by
  have closed : IsClosed (R.box η) := R.compact.isClosed.prod isClosed_Icc
  have m := closed.frontier_subset x.property
  intro e
  have hd : d x.val.1 = 0 := congrArg Prod.fst e
  have hz : x.val.2 = 0 := congrArg Prod.snd e
  have eq : interior (R.box η) = interior R.base ×ˢ Ioo (-η) η := by
    rw [Rect.box,interior_prod_eq,interior_Icc]
  refine x.property.2 (show x.val ∈ interior (R.box η) from ?_)
  rw [eq]
  exact ⟨h.inside _ m.1 hd,by rw [hz]; exact ⟨neg_lt_zero.mpr he,he⟩⟩

set_option maxHeartbeats 900000 in
theorem Index.no_vector (h : Index d R) (he : 0 < η)
    (w : ↥(frontier (R.box η)) → ℂ × ℂ) (cw : Continuous w)
    (hw : ∀ x, w x ≠ 0 ∧ Spin.project (d x.val.1,x.val.2) (w x) =
      (2 * Spin.radius (d x.val.1,x.val.2) : ℝ) • w x) : False := by
  have hu (x : frontier (R.box η)) (hx : 0 ≤ x.val.2 * η) : (w x).1 ≠ 0 :=
    Spin.upper (h.edge_ne he x) (hw x).1 (hw x).2
      (le_of_mul_le_mul_right (by simpa using hx : 0 * η ≤ x.val.2 * η) he)
  have hl (x : frontier (R.box η)) (hx : 0 ≤ x.val.2 * -η) : (w x).2 ≠ 0 := by
    apply Spin.lower (h.edge_ne he x) (hw x).1 (hw x).2
    change x.val.2 ≤ 0
    by_contra! hp
    exact (mul_neg_of_pos_of_neg hp (neg_lt_zero.mpr he)).not_ge hx
  obtain ⟨a,ca,ea⟩ := cap_phase (R := R) he η (.inl rfl) (fun x => (w x).1) cw.fst hu
  obtain ⟨b,cb,eb⟩ := cap_phase (R := R) he (-η) (.inr rfl) (fun x => (w x).2) cw.snd hl
  apply h.no_argument (fun x => b x - a x) (cb.sub ca)
  intro x hx
  let i : frontier (R.box η) := ⟨(x,0),R.equator he hx⟩
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,eb x hx,ea x hx]
  exact Spin.equator (h.edge_ne he i) (hw i).1 (hw i).2 rfl

end Quadrisecants.Family

