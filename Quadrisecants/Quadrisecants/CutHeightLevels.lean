import Quadrisecants.CutHeight

/-! On a small interval of heights the two intersections with the
arc stay on the two straight axes. -/

namespace Quadrisecants.EndCollar
open Set Metric
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K U : Set Y} {x : Y}

namespace CutBall

theorem axis_mem (B : CutBall K) {t : ℝ} (ht : |t| ≤ B.r) :
    ((0,t) : ℂ × ℝ) ∈ closedBall 0 B.r := by
  rw [mem_closedBall_zero_iff,Prod.norm_mk,norm_zero,Real.norm_eq_abs]
  exact max_le B.pos.le ht

theorem axis_in_arc (B : CutBall K) {t : ℝ} (ht : |t| ≤ B.r) : B.e (0,t) ∈ K :=
  (B.straight _ (B.axis_mem ht)).self_of_nhds.mpr rfl

def shrink (B : CutBall K) {r : ℝ} (pos : 0 < r) (le : r ≤ B.r) : CutBall K where
  e := B.e
  r := r
  pos := pos
  src := (closedBall_subset_closedBall le).trans B.src
  straight q hq := B.straight q (closedBall_subset_closedBall le hq)

theorem shrink_sub (B : CutBall K) {r : ℝ} (pos : 0 < r) (le : r ≤ B.r) :
    (B.shrink pos le).solid ⊆ B.solid :=
  image_mono (closedBall_subset_closedBall le)

end CutBall

namespace CutHeight
variable (P : CutHeight K x U)

theorem levels (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < P.left.r ∧ δ < P.right.r ∧ δ < P.H x ∧
      ∀ t : ℝ, |t| ≤ δ → K ∩ P.H ⁻¹' {t} = {P.left.e (0,t),P.right.e (0,t)} := by
  let D := K \ (P.left.hole ∪ P.right.hole)
  have hd : IsCompact D := hk.diff (P.left.isOpen.union P.right.isOpen)
  have off : (0 : ℝ) ∉ P.H '' D := by
    rintro ⟨y,hy,e⟩
    rcases P.zeros.subset ⟨hy.1,e⟩ with h | h
    · exact hy.2 (Or.inl ((show y = P.left.center from h).symm ▸ P.left.center_mem))
    exact hy.2 (Or.inr ((show y = P.right.center from h).symm ▸ P.right.center_mem))
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp
    ((hd.image P.H.continuous).isClosed.isOpen_compl.mem_nhds off)
  obtain ⟨δ,hδ,k⟩ := exists_between (lt_min hr
    (lt_min P.left.pos (lt_min P.right.pos P.positive)))
  obtain ⟨kr,k⟩ := lt_min_iff.mp k
  obtain ⟨kl,k⟩ := lt_min_iff.mp k
  obtain ⟨ku,kx⟩ := lt_min_iff.mp k
  refine ⟨δ,hδ,kl,ku,kx,fun t ht => ?_⟩
  have axis (B : CutBall K) (lt : δ < B.r)
      (h : ∀ q ∈ closedBall 0 B.r, P.H (B.e q) = q.2) :
      B.e (0,t) ∈ K ∩ P.H ⁻¹' {t} :=
    ⟨B.axis_in_arc (ht.trans lt.le),h _ (B.axis_mem (ht.trans lt.le))⟩
  have atLevel (B : CutBall K) (h : ∀ q ∈ closedBall 0 B.r, P.H (B.e q) = q.2)
      {z : Y} (hz : z ∈ K) (eq : P.H z = t) (hit : z ∈ B.hole) : z = B.e (0,t) := by
    obtain ⟨⟨w,u⟩,hw,rfl⟩ := B.hole_subset hit
    have w0 : w = 0 := (B.straight _ hw).self_of_nhds.mp hz
    have ut : u = t := (h _ hw).symm.trans eq
    rw [w0,ut]
  ext y
  constructor
  · rintro ⟨hy,h⟩
    have hit : y ∈ P.left.hole ∪ P.right.hole := by
      by_contra n
      have mem : t ∈ ball (0 : ℝ) r := by
        rw [mem_ball,Real.dist_eq,sub_zero]
        exact ht.trans_lt kr
      exact s mem ⟨y,⟨hy,n⟩,h⟩
    exact hit.imp (atLevel _ P.leftAxis hy h) (atLevel _ P.rightAxis hy h)
  · rintro (h | h)
    · exact (show y = _ from h).symm ▸ axis P.left kl P.leftAxis
    exact (show y = _ from h).symm ▸ axis P.right ku P.rightAxis

include P in
theorem shrink : ∃ Q : CutHeight K x U, x ∉ Q.left.solid ∧ x ∉ Q.right.solid := by
  obtain ⟨r,hr,h⟩ := exists_between (lt_min P.positive (lt_min P.left.pos P.right.pos))
  obtain ⟨hx,h⟩ := lt_min_iff.mp h
  obtain ⟨hl,hv⟩ := lt_min_iff.mp h
  have sl := P.left.shrink_sub hr hl.le
  have sr := P.right.shrink_sub hr hv.le
  let Q : CutHeight K x U :=
    ⟨P.H,P.left.shrink hr hl.le,P.right.shrink hr hv.le,sl.trans P.leftSub,
      sr.trans P.rightSub,P.apart.mono sl sr,P.positive,P.outside,P.zeros,
      fun q hq => P.leftAxis q (closedBall_subset_closedBall hl.le hq),
      fun q hq => P.rightAxis q (closedBall_subset_closedBall hv.le hq)⟩
  have miss (B : CutBall K) (br : B.r = r)
      (axis : ∀ q ∈ closedBall 0 B.r, P.H (B.e q) = q.2) : x ∉ B.solid := by
    rintro ⟨q,hq,eq⟩
    have l := mem_closedBall_zero_iff.mp hq
    rw [Prod.norm_def,Real.norm_eq_abs,br] at l
    exact hx.not_ge ((congrArg P.H eq.symm).trans (axis q hq) |>.le.trans
      ((le_abs_self _).trans (max_le_iff.mp l).2))
  exact ⟨Q,miss _ rfl Q.leftAxis,miss _ rfl Q.rightAxis⟩

end CutHeight
end
end Quadrisecants.EndCollar
