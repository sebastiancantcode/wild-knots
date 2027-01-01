import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Adaptive subdivision of a half-strip

Within band `n` use `m n` longitudinal cells. The transverse subdivision
on a shared side uses the larger of the two adjacent cell counts, so
both bands satisfy their own mesh bounds there.
-/

namespace Spacing

open Set

structure Grid (δ : ℕ → ℝ) where
  s : ℕ → ℝ
  w : ℕ → ℕ
  rank : ℕ → ℕ
  start : s 0 = 0
  strict : StrictMono s
  finite : ∀ n : ℕ, {i | s i ≤ (n : ℝ)}.Finite
  pos : ∀ i, 0 < w i
  lower : ∀ i, (rank i : ℝ) ≤ s i
  upper : ∀ i, s (i+1) ≤ (rank i : ℝ) + 1
  step : ∀ i, s (i+1) - s i ≤ δ (rank i)
  left : ∀ i, 1 / (w i : ℝ) ≤ δ (rank i)
  right : ∀ i, 1 / (w (i+1) : ℝ) ≤ δ (rank i)

/-- Locate each cell in its unique half-open band of indices. -/
private theorem bands (N : ℕ → ℕ) (h0 : N 0 = 0) (hm : StrictMono N) :
    ∃ r : ℕ → ℕ, (∀ i, N (r i) ≤ i ∧ i < N (r i + 1)) ∧
      ∀ n i, N n ≤ i → i < N (n+1) → r i = n := by
  have ex (i : ℕ) : ∃ n, N n ≤ i ∧ i < N (n+1) := by
    induction i with
    | zero => exact ⟨0, h0.le, h0.symm.trans_lt (hm (Nat.lt_succ_self 0))⟩
    | succ i ih =>
      obtain ⟨n, hn, h⟩ := ih
      rcases (Nat.succ_le_of_lt h).lt_or_eq with hl | he
      · exact ⟨n, hn.trans (Nat.le_succ _), hl⟩
      exact ⟨n+1, he.ge, he.trans_lt (hm (Nat.lt_succ_self _))⟩
  choose r hr using ex
  refine ⟨r, hr, ?_⟩
  intro n i hl hu
  exact le_antisymm (Nat.le_of_lt_succ (hm.lt_iff_lt.mp ((hr i).1.trans_lt hu)))
    (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hl.trans_lt (hr i).2)))

theorem exists_grid (δ : ℕ → ℝ) (h : ∀ n, 0 < δ n) : Nonempty (Grid δ) := by
  have ex (n : ℕ) : ∃ k : ℕ, 0 < k ∧ 1 / (k : ℝ) ≤ δ n := by
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (h n)
    exact ⟨j+1, Nat.succ_pos _, by simpa only [Nat.cast_succ] using hj.le⟩
  choose m hm hδ using ex
  have hp (n : ℕ) : 0 < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
  let N : ℕ → ℕ := Nat.rec 0 (fun n k => k + m n)
  have succ (n : ℕ) : N (n+1) = N n + m n := rfl
  have mono : StrictMono N := strictMono_nat_of_lt_succ fun n => by
    rw [succ]
    exact Nat.lt_add_of_pos_right (hm n)
  obtain ⟨r, hr, hr'⟩ := bands N rfl mono
  let s (i : ℕ) : ℝ := (r i : ℝ) + ((i : ℝ) - Nat.cast (N (r i))) / (m (r i) : ℝ)
  have edge (n : ℕ) : s (N n) = (n : ℝ) := by
    unfold s
    rw [hr' n (N n) le_rfl (mono (Nat.lt_succ_self n)), sub_self, zero_div, add_zero]
  -- The interpolation formula also holds at the right edge, where
  -- the index already belongs to the following band.
  have formula (n i : ℕ) (hl : N n ≤ i) (hu : i ≤ N (n+1)) :
      s i = (n : ℝ) + ((i : ℝ) - Nat.cast (N n)) / (m n : ℝ) := by
    rcases hu.lt_or_eq with hu | rfl
    · unfold s
      rw [hr' n i hl hu]
    rw [edge (n+1), Nat.cast_succ, succ n, Nat.cast_add, add_sub_cancel_left, div_self (hp n).ne']
  have diff (i : ℕ) : s (i+1) - s i = 1 / (m (r i) : ℝ) := by
    rw [formula (r i) (i+1) ((hr i).1.trans (Nat.le_succ _)) (hr i).2,
      formula (r i) i (hr i).1 (hr i).2.le, add_sub_add_left_eq_sub,
      ← sub_div, sub_sub_sub_cancel_right, Nat.cast_succ, add_sub_cancel_left]
  have strict : StrictMono s := strictMono_nat_of_lt_succ fun i =>
    sub_pos.mp ((diff i).symm ▸ div_pos zero_lt_one (hp (r i)))
  let w (i : ℕ) := max (m (r i)) (m (r (i-1)))
  have bound (n k : ℕ) (hk : m n ≤ k) : 1 / (k : ℝ) ≤ δ n :=
    (one_div_le_one_div_of_le (hp n) (Nat.cast_le.mpr hk)).trans (hδ n)
  refine ⟨⟨s, w, r, ?_, strict, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (edge 0).trans Nat.cast_zero
  · intro n
    apply (finite_Iic (N n)).subset
    intro i hi
    exact strict.le_iff_le.mp (le_trans hi (edge n).ge)
  · exact fun i => (hm _).trans_le (le_max_left _ _)
  · intro i
    exact (edge (r i)).symm.trans_le (strict.monotone (hr i).1)
  · intro i
    rw [← Nat.cast_succ, ← edge]
    exact strict.monotone (hr i).2
  · exact fun i => (diff i).trans_le (hδ _)
  · exact fun i => bound (r i) (w i) (le_max_left _ _)
  · intro i
    apply bound
    exact le_max_right _ _

end Spacing
