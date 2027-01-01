import Quadrisecants.PolygonGroupWalk

/-!
# Closing polygonal paths at a reference point

A reference walk is chosen exactly on the component accessible by
polygonal paths. Labels on every other component are trivial. Thus
the ambient open set need not be connected.
-/

namespace Quadrisecants.PolygonGroup.Class
noncomputable section
open Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (o : U) {x y z : U}

def based (p : Class x y) : Class o o :=
  if hx : Nonempty (Class o x) then
    if hy : Nonempty (Class o y) then
      ((choice hx).trans p).trans (choice hy).reverse
    else 1
  else 1

theorem based_trans (p : Class x y) (q : Class y z) :
    based o (p.trans q) = based o q * based o p := by
  by_cases hx : Nonempty (Class o x)
  · have hy : Nonempty (Class o y) := ⟨(choice hx).trans p⟩
    have hz : Nonempty (Class o z) := ⟨(choice hy).trans q⟩
    simp only [based, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
    change _ = (((choice hx).trans p).trans (choice hy).reverse).trans
      (((choice hy).trans q).trans (choice hz).reverse)
    rw [assoc ((choice hx).trans p), ← assoc (choice hy).reverse,
      ← assoc (choice hy).reverse, reverse_trans, nil_trans, ← assoc, ← assoc]
  · have hy : ¬ Nonempty (Class o y) := fun h => hx ⟨(choice h).trans p.reverse⟩
    simp only [based, dite_eq_right hx, dite_eq_right hy, one_mul]

@[simp] theorem based_nil (x : U) : based o (nil x) = 1 :=
  mul_left_cancel (a := based o (nil x)) (by rw [← based_trans, nil_trans, mul_one])

theorem based_injective (hx : Nonempty (Class o x)) (hy : Nonempty (Class o y)) :
    Function.Injective (based o (x := x) (y := y)) := by
  intro p q hp
  simp only [based, dite_eq_left hx, dite_eq_left hy] at hp
  exact cancel_left _ (cancel_right _ hp)

end
end Quadrisecants.PolygonGroup.Class
