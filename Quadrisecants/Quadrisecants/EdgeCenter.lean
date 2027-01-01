import Quadrisecants.Ladder
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoints of mesh edges

The sum over the unordered edge avoids choosing an orientation.
Between the midpoints of two adjacent edges the open segment has
strictly positive barycentric coordinates in their triangle.
-/

namespace Quadrisecants.Zipper

open Set

noncomputable section

/-- Half the coordinate sums on a finite set, used on two-element edges. -/
def center (p : Node → ℝ × ℝ) (u : Set Node) : ℝ × ℝ := by
  classical
  exact if h : u.Finite then
    ((∑ a ∈ h.toFinset, (p a).1) / 2, (∑ a ∈ h.toFinset, (p a).2) / 2)
  else 0

theorem center_pair (p : Node → ℝ × ℝ) (a b : Node) (h : a ≠ b) :
    center p {a,b} = (((p a).1 + (p b).1)/2, ((p a).2 + (p b).2)/2) := by
  have hf : ({a,b} : Set Node).Finite := (finite_singleton b).insert a
  rw [center, dite_eq_left hf, Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
  simp [h]

theorem center_mem {p : Node → ℝ × ℝ} {a b : Node} {K : Set (ℝ × ℝ)}
    (hk : Convex ℝ K) (h : a ≠ b) (ha : p a ∈ K) (hb : p b ∈ K) :
    center p {a,b} ∈ K := by
  have he : center p {a,b} = (1/2 : ℝ) • p a + (1/2 : ℝ) • p b := by
    rw [center_pair p a b h]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  rw [he]
  exact hk ha hb (by norm_num) (by norm_num) (by norm_num)

/-- The midpoint of a vertical edge is strictly between the two walls. -/
theorem row_midpoint {j m : ℕ} (hj : j < m) :
    0 < ((j : ℝ) / m + ((j+1 : ℕ) : ℝ) / m) / 2 ∧
      ((j : ℝ) / m + ((j+1 : ℕ) : ℝ) / m) / 2 < 1 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_le j |>.trans_lt hj)
  have h₁ := (div_lt_one hm).mpr (Nat.cast_lt.mpr hj)
  have h₂ := (div_le_one hm).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hj))
  have h₀ : 0 < ((j+1 : ℕ) : ℝ) / m :=
    div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hm
  exact ⟨half_pos (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hm.le) h₀),
    by linarith⟩

theorem row_midpoint_strict {m : ℕ} (hm : 0 < m) :
    StrictMono (fun j : ℕ => ((j : ℝ) / m + ((j+1 : ℕ) : ℝ) / m) / 2) := by
  intro j k hjk
  have h : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  exact div_lt_div_of_pos_right (add_lt_add
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) h)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hjk)) h)) zero_lt_two

theorem row_midpoint_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun j : ℕ => ((j : ℝ) / m + ((j+1 : ℕ) : ℝ) / m) / 2) :=
  (row_midpoint_strict hm).injective

/-- The coefficient of the shared vertex is always one half. The
other two coefficients are positive in the open segment. -/
theorem center_lineMap (p : Node → ℝ × ℝ) {a b c : Node}
    (hab : a ≠ b) (hac : a ≠ c) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ r t u : ℝ, 0 < r ∧ 0 < t ∧ 0 < u ∧ r + t + u = 1 ∧
      AffineMap.lineMap (center p {a,b}) (center p {a,c}) s =
        r • p a + t • p b + u • p c := by
  refine ⟨1/2, (1-s)/2, s/2, half_pos zero_lt_one,
    half_pos (sub_pos.mpr hs.2), half_pos hs.1, by ring, ?_⟩
  rw [center_pair p a b hab, center_pair p a c hac, AffineMap.lineMap_apply_module]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

end
end Quadrisecants.Zipper
