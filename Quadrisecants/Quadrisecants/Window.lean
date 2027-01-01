import Quadrisecants.Focus

/-! The base is a rectangle in sheared coordinates. -/

namespace Quadrisecants.Family
open Set Face Columns
noncomputable section

abbrev Base := ℝ × ℝ

structure Rect where
  l : ℝ
  r : ℝ
  t : ℝ
  lr : l < r
  ht : 0 < t

def Rect.base (R : Rect) : Set Base := Icc R.l R.r ×ˢ Icc (-R.t) R.t

theorem Rect.compact (R : Rect) : IsCompact R.base := isCompact_Icc.prod isCompact_Icc

theorem Rect.interior_base (R : Rect) :
    interior R.base = Ioo R.l R.r ×ˢ Ioo (-R.t) R.t := by
  rw [Rect.base,interior_prod_eq,interior_Icc,interior_Icc]

def phaseOf (d : Base → ℂ) (x y : ℝ) : ℂ := NormedSpace.normalize (d (x,y))

structure Index (d : Base → ℂ) (R : Rect) : Prop where
  cont : ContinuousOn d R.base
  inside : ∀ i ∈ R.base, d i = 0 → i ∈ interior R.base
  wind : ∃ n : ℤ, n ≠ 0 ∧ turn (phaseOf d) R.l R.r (-R.t) R.t = n * (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ψ : ℂ → E
  cont : Continuous ψ
  inj : Function.Injective ψ
  unit : ∀ x, ‖ψ x‖ = 1
  opened : ∀ W ⊆ {v : ℂ × ℝ | -1 < v.2}, IsOpen W → IsOpen (Secant.model ψ '' W)

structure View (H : Chart E) (K : Set E) (D : Set Base) where
  point : Base → E
  x : Base → ℂ
  cp : ContinuousOn point D
  cx : ContinuousOn x D
  mem : ∀ i ∈ D, point i ∈ K
  pos : ∀ i ∈ D, 0 < ‖point i‖
  dir : ∀ i ∈ D, H.ψ (x i) = direction (point i)

variable {K : Set E} {H : Chart E} {D : Set Base}

def diff (p q : View H K D) (i : Base) := q.x i - p.x i

theorem diff_zero (p q : View H K D) {i : Base} (hi : i ∈ D) :
    diff p q i = 0 ↔ i ∈ coincidences p.point q.point := by
  rw [diff,sub_eq_zero,← H.inj.eq_iff,p.dir i hi,q.dir i hi,eq_comm]
  rfl

/-- The compact coincidence set C admits rectangles of nonzero
winding in every neighborhood. The far point on C is p. -/
structure Window (K : Set E) where
  H : Chart E
  D : Set Base
  C : Set Base
  p : View H K D
  q : View H K D
  domain : IsOpen D
  sub : C ⊆ D
  compact : IsCompact C
  nonempty : C.Nonempty
  same : C ⊆ coincidences p.point q.point
  order : ∀ i ∈ C, ‖q.point i‖ < ‖p.point i‖
  locate : ∀ W, IsOpen W → C ⊆ W →
    ∃ R : Rect, C ⊆ interior R.base ∧ R.base ⊆ W ∩ D ∧ Index (diff p q) R

end
end Quadrisecants.Family

