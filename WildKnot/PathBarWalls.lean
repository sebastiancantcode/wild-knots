module

public import WildKnot.TubeLiftPatternWallData

@[expose] public section

/-!
# Consistency of the wall labels

Away from intersections of grid lines the two orders of crossing agree
because the labels are locally constant on each wall. At the intersections,
the six conjugation relations of the pattern give the necessary identities.
-/

namespace WildKnot.Clasp.Wall
open Pattern Fox Fox.Letter
noncomputable section

theorem conjugate (a : Arc) :
    gen (outgoing a) * Link.word [over a] = Link.word [over a] * gen a := by
  have h : Link.word (relator a) = 1 := (Link.word_eq _ _).mpr (.rel a)
  have hi : Link.word [inverse (over a)] = (Link.word [over a])⁻¹ := by
    cases over a with
    | pos b => exact Link.negative b
    | neg b => rw [Link.negative,inv_inv]; rfl
  change gen (outgoing a) *
    (Link.word [over a] * (Link.word [neg a] * Link.word [inverse (over a)])) = 1 at h
  rw [hi,Link.negative,← mul_assoc,← mul_assoc] at h
  rw [mul_inv_eq_one] at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem rel0 : (gen 6)⁻¹ * gen 1 = gen 0 * (gen 6)⁻¹ := by
  have h : gen 1 * gen 6 = gen 6 * gen 0 := conjugate 0
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h,mul_inv_cancel_right]

theorem rel1 : gen 4 * gen 2 = gen 1 * gen 4 := by
  have h := conjugate 1
  change gen 2 * Link.word [neg 4] = Link.word [neg 4] * gen 1 at h
  rw [Link.negative] at h
  change gen 2 * (gen 4)⁻¹ = (gen 4)⁻¹ * gen 1 at h
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc,h,mul_inv_cancel_left]

theorem rel2 : (gen 6)⁻¹ * (gen 2)⁻¹ = (gen 3)⁻¹ * (gen 6)⁻¹ := by
  have h := conjugate 2
  change gen 3 * Link.word [neg 6] = Link.word [neg 6] * gen 2 at h
  rw [Link.negative] at h
  change gen 3 * (gen 6)⁻¹ = (gen 6)⁻¹ * gen 2 at h
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,h,mul_inv_cancel_right]

theorem rel3 : (gen 2)⁻¹ * (gen 3)⁻¹ = (gen 4)⁻¹ * (gen 2)⁻¹ := by
  have h := conjugate 3
  change gen 4 * Link.word [neg 2] = Link.word [neg 2] * gen 3 at h
  rw [Link.negative] at h
  change gen 4 * (gen 2)⁻¹ = (gen 2)⁻¹ * gen 3 at h
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,h,mul_inv_cancel_right]

theorem rel4 : (gen 6)⁻¹ * gen 5 = gen 4 * (gen 6)⁻¹ := by
  have h : gen 5 * gen 6 = gen 6 * gen 4 := conjugate 4
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h,mul_inv_cancel_right]

theorem rel5 : (gen 1)⁻¹ * gen 0 = gen 5 * (gen 1)⁻¹ := by
  have h : gen 0 * gen 1 = gen 1 * gen 5 := conjugate 5
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h,mul_inv_cancel_right]

theorem jumps_constant {L : List Step} {x : ℝ} (y z : ℝ)
    (h : ∀ s ∈ L, x ≠ s.lo ∧ x ≠ s.hi) :
    jumps L x y z false = jumps L x y z true := by
  unfold jumps
  apply congrArg List.prod
  apply List.map_congr_left
  intro s hs
  obtain ⟨hl,hr⟩ := h s hs
  simp [Step.jump,le_iff_lt_or_eq,hl.symm,hr]

theorem jumps_absent {L : List Step} {y : ℝ} (x z : ℝ)
    (h : ∀ s ∈ L, y ≠ s.fixed) (b : Bool) : jumps L x y z b = 1 := by
  unfold jumps
  apply List.prod_eq_one
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  simp [Step.jump,h s hs]

theorem off_x (x y z : ℝ) (hx : 0 ≤ x ∧ x < 100)
    (h₀ : x ≠ 0) (h₂ : x ≠ 20) (h₃ : x ≠ 30) (h₄ : x ≠ 40)
    (h₅ : x ≠ 50) (h₆ : x ≠ 60) (h₇ : x ≠ 70) : (raw x y z).ok := by
  have he : ∀ s ∈ horizontal, x ≠ s.lo ∧ x ≠ s.hi := by
    have hn : x ≠ -30 := by linarith
    have hm : x ≠ -70 := by linarith
    simp [horizontal,h₀,h₂,h₃,h₄,h₅,h₆,h₇,hn,hm,hx.2.ne]
  have hv : ∀ s ∈ vertical, x ≠ s.fixed := by
    simp [vertical,h₀,h₂,h₃,h₄,h₆,h₇]
  simp [Code.ok,raw,jumps_absent y z hv,jumps_constant y z he]

theorem off_y (x y z : ℝ) (hy : -100 < y ∧ y < 100)
    (h₀ : y ≠ -20) (h₁ : y ≠ -10) (h₂ : y ≠ 0) (h₃ : y ≠ 10)
    (h₄ : y ≠ 20) : (raw x y z).ok := by
  have he : ∀ s ∈ vertical, y ≠ s.lo ∧ y ≠ s.hi := by
    simp [vertical,h₀,h₁,h₂,h₃,h₄,hy.1.ne',hy.2.ne]
  have hv : ∀ s ∈ horizontal, y ≠ s.fixed := by
    simp [horizontal,h₀,h₁,h₂,h₃,h₄]
  simp [Code.ok,raw,jumps_absent x z hv,jumps_constant x z he]

def YNode (y : ℝ) : Prop := y = -20 ∨ y = -10 ∨ y = 0 ∨ y = 10 ∨ y = 20

set_option maxHeartbeats 2000000 in
private theorem at_0 (y z : ℝ) (hy : YNode y) (hz : z < 100) : (raw 0 y z).ok := by
  rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Code.ok,raw,jumps,horizontal,vertical,Step.jump,hz] <;>
    split_ifs <;> first | rfl | exact rel0 | exact rel2 | exact rel4

def PositiveNode (x : ℝ) : Prop :=
  x = 20 ∨ x = 30 ∨ x = 40 ∨ x = 50 ∨ x = 60 ∨ x = 70

set_option maxHeartbeats 5000000 in
private theorem at_positive (x y z : ℝ) (hx : PositiveNode x) (hy : YNode y) :
    (raw x y z).ok := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Code.ok,raw,jumps,horizontal,vertical,Step.jump] <;>
    split_ifs <;> first | rfl | exact rel1 | exact rel3 | exact rel5 | linarith

theorem raw_ok (x y z : ℝ) (hx : 0 ≤ x ∧ x < 100) (hy : -100 < y ∧ y < 100)
    (hz : z < 100) : (raw x y z).ok := by
  by_cases hy' : YNode y
  · by_cases h₀ : x = 0
    · subst x
      exact at_0 _ _ hy' hz
    by_cases hx' : PositiveNode x
    · exact at_positive _ _ _ hx' hy'
    simp only [PositiveNode,not_or] at hx'
    exact off_x _ _ _ hx h₀ hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2.1 hx'.2.2.2.2.1 hx'.2.2.2.2.2
  simp only [YNode,not_or] at hy'
  exact off_y _ _ _ hy hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2.1 hy'.2.2.2.2

end
end WildKnot.Clasp.Wall
