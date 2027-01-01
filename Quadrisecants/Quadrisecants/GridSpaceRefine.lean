import Quadrisecants.GridSpace
import Quadrisecants.GridRefine

/-! Dyadic refinement respects the lattice parent map, including at
negative coordinates. A coarse cell is the union of its eight children. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set
noncomputable section

@[simp] theorem coord_parent (p : Cube) (i : Fin 3) : coord (parent p) i = coord p i / 2 := by
  fin_cases i <;> rfl

theorem cell_parent (n : ℕ) (p : Cube) : cell (n+1) p ⊆ cell n (parent p) := by
  intro x hx
  apply mem_cell.mpr
  intro i
  obtain ⟨lo,hi⟩ := mem_cell.mp hx i
  rw [pow_succ,← mul_assoc] at lo hi
  have left : (2:ℝ) * coord (parent p) i ≤ coord p i := by
    exact_mod_cast (show 2 * coord (parent p) i ≤ coord p i by rw [coord_parent]; omega)
  have right : (coord p i:ℝ) + 1 ≤ 2 * ((coord (parent p) i:ℝ) + 1) := by
    exact_mod_cast (show coord p i + 1 ≤ 2 * (coord (parent p) i + 1) by rw [coord_parent]; omega)
  constructor <;> linarith

private theorem bisect (k : ℤ) (x : ℝ) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ) + 1) :
    ∃ i : ℤ, i / 2 = k ∧ (i:ℝ) ≤ x * 2 ∧ x * 2 ≤ (i:ℝ) + 1 := by
  by_cases h : x * 2 ≤ 2 * k + 1
  · refine ⟨2 * k,by omega,?_⟩
    push_cast
    constructor <;> linarith
  · refine ⟨2 * k + 1,by omega,?_⟩
    push_cast
    constructor <;> linarith

theorem cell_children (n : ℕ) (p : Cube) :
    cell n p = ⋃ q ∈ children p, cell (n+1) q := by
  ext x
  constructor
  · intro hx
    choose v hv hlo hhi using fun i => bisect (coord p i) (x i * 2^n)
      (mem_cell.mp hx i).1 (mem_cell.mp hx i).2
    refine mem_iUnion₂.mpr ⟨fromCoord v,(mem_children _ _).mpr ?_,mem_cell.mpr ?_⟩
    · apply coord_injective
      funext i
      rw [coord_parent,coord_fromCoord,hv i]
    · intro i
      rw [coord_fromCoord,pow_succ,← mul_assoc]
      exact ⟨hlo i,hhi i⟩
  · intro hx
    obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hx
    rw [← (mem_children _ _).mp hq]
    exact cell_parent n q h

end
end Quadrisecants.LiftedSplit.Grid
