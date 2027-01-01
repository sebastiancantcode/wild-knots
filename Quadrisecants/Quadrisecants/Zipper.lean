import Quadrisecants.Ladder
import Mathlib.Algebra.Order.Field.Basic

/-!
# A staircase between two arbitrary subdivisions

Merge the two lists of normalized subdivision points by comparing the next
points with integer arithmetic. Break ties by advancing the first row.
Each current point stays at or before the next point of the opposite row.
Only the final distance estimate needs real arithmetic.
-/

namespace Quadrisecants.Zipper

variable {m n k x y : ℕ}

private def advance (m n : ℕ) (p : Node) : Node :=
  if p.1 < m ∧ (p.2 = n ∨ (p.1 + 1) * n ≤ (p.2 + 1) * m) then (p.1 + 1, p.2)
  else if p.2 < n then (p.1, p.2 + 1)
  else p

private def walk (m n : ℕ) : ℕ → Node
  | 0 => (0, 0)
  | k + 1 => advance m n (walk m n k)

private structure Valid (m n k : ℕ) (p : Node) : Prop where
  left : p.1 ≤ m
  right : p.2 ≤ n
  total : p.1 + p.2 = k
  left_le : p.1 * n ≤ (p.2 + 1) * m
  right_le : p.2 * m ≤ (p.1 + 1) * n

/-- If the opposite row is exhausted, its formal next point is past one. -/
private theorem past_end (hx : x < m) (hy : y = n) :
    (x + 1) * n ≤ (y + 1) * m := by
  subst y
  calc
    _ ≤ m * n := Nat.mul_le_mul_right _ hx
    _ = n * m := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ n)

private theorem advance_spec {p : Node} (hp : Valid m n k p) (hk : k < m + n) :
    Valid m n (k + 1) (advance m n p) ∧
    (((advance m n p).1 = p.1 + 1 ∧ (advance m n p).2 = p.2) ∨
     ((advance m n p).1 = p.1 ∧ (advance m n p).2 = p.2 + 1)) := by
  obtain ⟨hx, hy, hsum, hl, hr⟩ := hp
  unfold advance
  split
  · rename_i h
    have hnext := h.2.elim (past_end h.1) id
    refine ⟨⟨h.1, hy, ?_, hnext, hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩,
      .inl ⟨rfl, rfl⟩⟩
    change p.1 + 1 + p.2 = k + 1
    omega
  · rename_i h
    have hny : p.2 < n := by omega
    rw [ite_eq_left hny]
    have hnext : (p.2 + 1) * m ≤ (p.1 + 1) * n := by
      rcases hx.eq_or_lt with hxm | hxm
      · exact past_end hny hxm
      · exact le_of_not_ge (fun hle => h ⟨hxm, .inr hle⟩)
    refine ⟨⟨hx, hny, ?_, hl.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), hnext⟩,
      .inr ⟨rfl, rfl⟩⟩
    change p.1 + (p.2 + 1) = k + 1
    omega

private theorem valid (m n k : ℕ) (hk : k ≤ m + n) : Valid m n k (walk m n k) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, by simp [walk], by simp [walk]⟩
  | succ k ih => exact (advance_spec (ih (by omega)) hk).1

private theorem one_step (hm : 0 < m) (hn : 0 < n) (h : x * n ≤ (y + 1) * m) :
    (x : ℝ) / m - (y : ℝ) / n ≤ 1 / (n : ℝ) := by
  rw [sub_le_iff_le_add', ← add_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)
    (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  exact_mod_cast h

/-- A computable choice of path. After the final step the indices stay
at the two row endpoints. -/
def path (hm : 0 < m) (hn : 0 < n) : Path m n where
  a k := (walk m n k).1
  b k := (walk m n k).2
  a0 := rfl
  b0 := rfl
  alast := by
    obtain ⟨hx, hy, hsum, _, _⟩ := valid m n (m + n) le_rfl
    omega
  blast := by
    obtain ⟨hx, hy, hsum, _, _⟩ := valid m n (m + n) le_rfl
    omega
  step k hk := (advance_spec (valid m n k hk.le) hk).2
  bound k hk := ⟨(valid m n k hk).left, (valid m n k hk).right⟩
  close k hk := by
    have h := valid m n k hk
    exact abs_sub_le_iff.mpr ⟨(one_step hm hn h.left_le).trans (le_max_right _ _),
      (one_step hn hm h.right_le).trans (le_max_left _ _)⟩

/-- Apply the construction independently to every pair of adjacent rows. -/
def rows {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) : Rows w :=
  fun i => path (hw i) (hw (i + 1))

end Quadrisecants.Zipper
