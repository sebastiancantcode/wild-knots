import Quadrisecants.Window

/-! Uniform rectangular grids and their refinements. -/

namespace Quadrisecants.Grid

noncomputable section
open Set Family

def node (a b : ℝ) (n i : ℕ) : ℝ := a + (b - a) * i / n

def span (a b : ℝ) (n i : ℕ) : Set ℝ := Icc (node a b n i) (node a b n (i+1))

def cell (R : Rect) (n i j : ℕ) : Set Base :=
  span R.l R.r n i ×ˢ span (-R.t) R.t n j

variable {a b : ℝ} {n m i j : ℕ}

@[simp] theorem node_zero (a b : ℝ) (n : ℕ) : node a b n 0 = a := by
  simp [node]

@[simp] theorem node_last (a b : ℝ) (hn : 0 < n) : node a b n n = b := by
  rw [node, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne', add_sub_cancel]

theorem node_mono (hab : a ≤ b) (n : ℕ) : Monotone (node a b n) := by
  intro i j hij
  exact add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij)
      (sub_nonneg.mpr hab)) (Nat.cast_nonneg n)) _

theorem node_mul (a b : ℝ) (n i : ℕ) (hm : 0 < m) :
    node a b (n*m) (i*m) = node a b n i := by
  rw [node, node, Nat.cast_mul, Nat.cast_mul, ← mul_assoc,
    mul_div_mul_right _ _ (Nat.cast_pos.mpr hm).ne']

theorem node_mem (hab : a ≤ b) (hn : 0 < n) (hi : i ≤ n) : node a b n i ∈ Icc a b :=
  ⟨(node_zero a b n).symm.trans_le (node_mono hab n (Nat.zero_le i)),
    (node_mono hab n hi).trans_eq (node_last a b hn)⟩

theorem span_sub (hab : a ≤ b) (hi : i < n) : span a b n i ⊆ Icc a b :=
  Icc_subset_Icc (node_mem hab (Nat.zero_lt_of_lt hi) hi.le).1
    (node_mem hab (Nat.zero_lt_of_lt hi) (Nat.succ_le_of_lt hi)).2

theorem block_lt (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  calc
    i*m+j < i*m+m := Nat.add_lt_add_left hj _
    _ = (i+1)*m := (Nat.succ_mul i m).symm
    _ ≤ n*m := Nat.mul_le_mul_right m hi

theorem cell_sub (R : Rect) (hi : i < n) (hj : j < n) : cell R n i j ⊆ R.base :=
  prod_mono (span_sub R.lr.le hi) (span_sub (neg_le_self R.ht.le) hj)

theorem span_refine (hab : a ≤ b) (n i : ℕ) {s : ℕ} (hs : s < m) :
    span a b (n*m) (i*m+s) ⊆ span a b n i := by
  have hm := Nat.zero_lt_of_lt hs
  refine Icc_subset_Icc ?_ ?_
  · rw [← node_mul a b n i hm]
    exact node_mono hab _ (Nat.le_add_right _ _)
  · rw [← node_mul a b n (i+1) hm, Nat.succ_mul, Nat.add_assoc]
    exact node_mono hab _ (Nat.add_le_add_left hs _)

theorem cell_refine (R : Rect) (n i j : ℕ) {s t : ℕ} (hs : s < m) (ht : t < m) :
    cell R (n*m) (i*m+s) (j*m+t) ⊆ cell R n i j :=
  prod_mono (span_refine R.lr.le n i hs) (span_refine (neg_le_self R.ht.le) n j ht)

theorem node_step (a b : ℝ) (n i : ℕ) :
    node a b n (i+1) - node a b n i = (b - a) / n := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

theorem dist_le_span {x y : ℝ} (hx : x ∈ span a b n i) (hy : y ∈ span a b n i) :
    dist x y ≤ (b - a) / n := by
  rw [Real.dist_eq, ← node_step a b n i, abs_le, neg_sub]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem fine (R : Rect) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i j, ∀ x ∈ cell R n i j, ∀ y ∈ cell R n i j,
      dist x y < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R.r - R.l) (R.t - -R.t) / δ)
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0] with n hn hp
  have h := (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hn))
  rw [mul_comm] at h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨hl, ht⟩ := max_lt_iff.mp h
  intro i j x hx y hy
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨(dist_le_span hx.1 hy.1).trans_lt ((div_lt_iff₀ hn').mpr hl),
    (dist_le_span hx.2 hy.2).trans_lt ((div_lt_iff₀ hn').mpr ht)⟩

end
end Quadrisecants.Grid
