import Quadrisecants.Ladder
import Mathlib.Data.Set.Card

/-!
# The three edges swept out by a row step

Consecutive rungs share exactly the endpoint on the stationary row.
The advancing endpoint sweeps out a wall on the other row.
-/

namespace Quadrisecants.Zipper

open Set

private theorem advance_left (a b c : Node) :
    ({a,b} : Set Node) ∪ {c,b} = {a,c,b} := by
  ext p
  simp only [mem_union,mem_insert_iff,mem_singleton_iff]
  grind

private theorem advance_right (a b c : Node) :
    ({a,b} : Set Node) ∪ {a,c} = {a,b,c} := by
  ext p
  simp only [mem_union,mem_insert_iff,mem_singleton_iff]
  grind

private theorem pair_in_three {u : Set Node} (hu : u.ncard = 2) (a b c : Node) :
    u ⊆ {a,b,c} ↔ u = {a,b} ∨ u = {a,c} ∨ u = {b,c} := by
  obtain ⟨x,y,hxy,rfl⟩ := ncard_eq_two.mp hu
  simp only [pair_subset_iff,mem_insert_iff,mem_singleton_iff,pair_eq_pair_iff]
  grind

variable {w : ℕ → ℕ} (Z : Rows w)

theorem triangle (q : Face w) : (face Z q).ncard = 3 := by
  rcases q with ⟨⟨i,k⟩,hq⟩
  dsimp only [face,rung]
  rcases (Z i).step k hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb,advance_left]
    refine ncard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp
  rw [ha,hb,advance_right]
  refine ncard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp

/-- The only possible two-element subsets are the two rungs and
the one wall whose index advances in this step. -/
theorem classify (q : Face w) {u : Set Node} (hu : u.ncard = 2) :
    u ⊆ face Z q ↔
      u = rung Z q.val.1 q.val.2 ∨ u = rung Z q.val.1 (q.val.2 + 1) ∨
      (u = wall q.val.1 ((Z q.val.1).a q.val.2) ∧
        (Z q.val.1).a (q.val.2 + 1) = (Z q.val.1).a q.val.2 + 1) ∨
      (u = wall (q.val.1 + 1) ((Z q.val.1).b q.val.2) ∧
        (Z q.val.1).b (q.val.2 + 1) = (Z q.val.1).b q.val.2 + 1) := by
  rcases q with ⟨⟨i,k⟩,hq⟩
  dsimp only [face,rung,wall]
  rcases (Z i).step k hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb,advance_left,pair_in_three hu]
    simp [or_left_comm,or_comm]
  rw [ha,hb,advance_right,pair_in_three hu]
  simp

end Quadrisecants.Zipper
