import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Explicit four-hit witness for the analytic torus trefoil

Parametrize the source by the unit circle (q,t). On this circle the
polynomial coordinates below equal those of the trigonometric model.
The witness uses the upper semicircle in decreasing q, followed by the
lower one in increasing q. A quartic in the negative product of the two
abscissas replaces the inverse-function argument in the note.
-/
namespace Quadrisecants.Witness

noncomputable section

def X (q : ℝ) := 8*q^5 - 2*q^3 - 3*q
def Y (q t : ℝ) := (8*q^4 + 2*q^2 - 1)*t
def Z (q t : ℝ) := 2*q*t
def H (q : ℝ) := 8*q^3 + 2*q - 1/q

def quartic (x : ℝ) := 64*x^4 + 16*x^3 + 8*x^2 + 6*x - 1

lemma small_root : ∃ x : ℝ, x ∈ Set.Icc (133/1000) (134/1000) ∧ quartic x = 0 := by
  have hc : Continuous quartic := by unfold quartic; fun_prop
  exact intermediate_value_Icc (by norm_num : (133:ℝ)/1000 ≤ 134/1000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [quartic])

lemma circle_pair : ∃ q r : ℝ, 87/100 < q ∧ q < 92/100 ∧ -1/4 < r ∧ r < 0 ∧
    X q = X r ∧ H q = H r := by
  obtain ⟨x, ⟨lo, hi⟩, hx⟩ := small_root
  have xpos : 0 < x := by linarith
  let z := 1/(8*x) - 1/4
  have zl : 68/100 < z := by
    unfold z
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
  have zu : z < 70/100 := by
    unfold z
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  let s := Real.sqrt (z-x)
  let d := Real.sqrt (z+3*x)
  have hs : s^2 = z-x := Real.sq_sqrt (by linarith)
  have hd : d^2 = z+3*x := Real.sq_sqrt (by linarith)
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  have sl : 73/100 < s := by nlinarith
  have su : s < 76/100 := by nlinarith
  have dl : 103/100 < d := by nlinarith
  have du : d < 106/100 := by nlinarith
  let q := (s+d)/2
  let r := (s-d)/2
  have ql : 87/100 < q := by unfold q; linarith
  have ru : r < 0 := by unfold r; linarith
  have qr : q*r = -x := by unfold q r; nlinarith
  have qr2 : q^2+q*r+r^2 = z := by unfold q r; nlinarith
  refine ⟨q, r, ql, by unfold q; linarith, by unfold r; linarith, ru, ?_, ?_⟩
  · have poly : 8*z^2 + 8*x*z - 8*x^2 - 2*z - 3 = 0 := by
      unfold z
      field_simp
      unfold quartic at hx
      linarith
    have e : 8*(q^2+q*r+r^2)^2 - 8*(q*r)*(q^2+q*r+r^2) - 8*(q*r)^2 -
        2*(q^2+q*r+r^2) - 3 = 0 := by rw [qr2, qr]; linarith
    unfold X
    linear_combination (q-r)*e
  · have hz : (8*z+2)*x=1 := by unfold z; field_simp; ring
    have e : (8*(q^2+q*r+r^2)+2)*(q*r)+1 = 0 := by rw [qr2,qr]; linarith
    have qpos : 0 < q := by linarith
    have rn := ne_of_lt ru
    unfold H
    field_simp
    linear_combination (q-r)*e

/-- The affine equation along one meridian. -/
lemma on_line {q : ℝ} (hq : q ≠ 0) (t : ℝ) : 2 * Y q t = H q * Z q t := by
  unfold H Y Z
  field_simp

/-- A four-hit witness in circle coordinates. The input points are ordered
counterclockwise starting in quadrant I. Heights alternate in sign, and
the common x-coordinate is positive. -/
theorem alternating_witness :
    ∃ q r t u m c : ℝ, 0 < q ∧ q < 1 ∧ -1 < r ∧ r < 0 ∧ 0 < t ∧ 0 < u ∧
    q^2 + t^2 = 1 ∧ r^2 + u^2 = 1 ∧ 0 < c ∧
    X q = c ∧ X r = c ∧
    2 * Y q t = m * Z q t ∧ 2 * Y r u = m * Z r u ∧
    2 * Y r (-u) = m * Z r (-u) ∧ 2 * Y q (-t) = m * Z q (-t) ∧
    Z q t > 0 ∧ Z r u < 0 ∧ Z r (-u) > 0 ∧ Z q (-t) < 0 ∧
    Z q t > Z r (-u) := by
  obtain ⟨q, r, ql, qu, rl, ru, xx, hh⟩ := circle_pair
  have qp : 0 < q := by linarith
  have qt : 0 < 1-q^2 := by nlinarith
  have rt : 0 < 1-r^2 := by nlinarith
  let t := Real.sqrt (1-q^2)
  let u := Real.sqrt (1-r^2)
  have tp : 0 < t := Real.sqrt_pos.2 qt
  have up : 0 < u := Real.sqrt_pos.2 rt
  have ht : t^2 = 1-q^2 := Real.sq_sqrt qt.le
  have hu : u^2 = 1-r^2 := Real.sq_sqrt rt.le
  have cx : 0 < X q := by
    have h : 0 < 4*q^2-3 := by nlinarith
    have e : X q = (1+2*q^2)*q*(4*q^2-3) := by unfold X; ring
    rw [e]
    positivity
  have hr (w : ℝ) : 2 * Y r w = H q * Z r w := by
    rw [hh]; exact on_line ru.ne w
  refine ⟨q,r,t,u,H q,X q,qp,by linarith,by linarith,ru,tp,up,by linarith,by linarith,
          cx,rfl,xx.symm,on_line qp.ne' t,hr u,hr (-u),on_line qp.ne' (-t),?_,?_,?_,?_,?_⟩
  · unfold Z; positivity
  · exact mul_neg_of_neg_of_pos (by linarith : 2*r < 0) up
  · exact mul_pos_of_neg_of_neg (by linarith : 2*r < 0) (neg_neg_of_pos up)
  · exact mul_neg_of_pos_of_neg (by positivity : 0 < 2*q) (neg_neg_of_pos tp)
  · have tl : 38/100 < t := by nlinarith
    have uu : u < 1 := by nlinarith
    unfold Z
    nlinarith [mul_pos (sub_pos.mpr ql) (sub_pos.mpr tl),
      mul_pos (sub_pos.mpr rl) (sub_pos.mpr uu)]

end
end Quadrisecants.Witness

