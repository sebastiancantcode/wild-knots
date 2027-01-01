import Quadrisecants.Rails
import Quadrisecants.CellSize

/-!
# Marking a mesh by the sign of the separating function

The first front vertex at or above the cut is nonnegative, including
when it lies exactly at the cut. Its predecessor determines the gate.
-/

namespace Quadrisecants.Zipper

open Set

private theorem front_cut {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 < d) (hd' : d < 1) :
    ∃ k < m, ∀ j : ℕ, (j : ℝ) / m < d ↔ j ≤ k := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hend : d ≤ (m : ℝ) / m := by rw [div_self hp.ne']; exact hd'.le
  have ex : ∃ j : ℕ, d ≤ (j : ℝ) / m := ⟨m,hend⟩
  have hle : Nat.find ex ≤ m := Nat.find_min' ex hend
  have hpos : 0 < Nat.find ex := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := Nat.find_spec ex
    rw [he, Nat.cast_zero, zero_div] at h
    exact hd.not_ge h
  refine ⟨Nat.find ex - 1, by omega, ?_⟩
  intro j
  have hj : j ≤ Nat.find ex - 1 ↔ j < Nat.find ex := by omega
  rw [hj]
  constructor
  · intro h
    exact lt_of_not_ge fun hge => h.not_ge ((Nat.find_spec ex).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hp.le))
  · exact fun h => lt_of_not_ge (Nat.find_min ex h)

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (f : Plane → ℝ) (d : ℝ)

theorem marking (hb : ∀ x : ℝ, 0 ≤ x → f (x,0) < 0)
    (ht : ∀ x : ℝ, 0 ≤ x → 0 < f (x,1))
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, f (0,y) = y - d) :
    ∃ C : Rails G.w, ∀ i, C.col i = true ↔ f (pos G i) < 0 := by
  have hd : 0 < d := sub_neg.mp ((hf 0 (left_mem_Icc.mpr zero_le_one)).symm.trans_lt
    (hb 0 le_rfl))
  have hd' : d < 1 := sub_pos.mp ((ht 0 le_rfl).trans_eq (hf 1 (right_mem_Icc.mpr zero_le_one)))
  obtain ⟨k,hk,cut⟩ := front_cut (G.pos 0) hd hd'
  let col := fun i : Node => decide (f (pos G i) < 0)
  have color (i : Node) : col i = true ↔ f (pos G i) < 0 := decide_eq_true_iff
  have hs (i : ℕ) : 0 ≤ G.s i := G.start.symm.trans_le (G.strict.monotone (Nat.zero_le i))
  have hw (i : ℕ) : 0 < (G.w i : ℝ) := Nat.cast_pos.mpr (G.pos i)
  refine ⟨⟨col, ?_, ?_, k, hk, ?_⟩, color⟩
  · intro i
    apply (color _).mpr
    simpa only [pos, Nat.cast_zero, zero_div] using hb _ (hs i)
  · intro i
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, color]
    simpa only [pos, div_self (hw i).ne'] using (ht _ (hs i)).not_gt
  · intro j hj
    have hy : (j : ℝ) / G.w 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (hw 0).le, (div_le_one (hw 0)).mpr (Nat.cast_le.mpr hj)⟩
    rw [color]
    change f (G.s 0, (j : ℝ) / G.w 0) < 0 ↔ j ≤ k
    rw [G.start, hf _ hy, sub_neg, cut]

end Quadrisecants.Zipper
