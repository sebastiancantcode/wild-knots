module

public import WildKnot.EnergyHeights

@[expose] public section

/-!
# Finite open covers with bounded angular lifts

The simple connectivity condition is imposed on individual members.
On nonempty pairwise intersections only path connectivity is needed.
The bound concerns differences in a single lift, so it is unaffected
by changing the lift by an integer on a member.
-/

namespace WildKnot.Energy

structure GoodCover {Y : Type} [TopologicalSpace Y] (p : C(Y,Target)) where
  J : Type
  [finite : Fintype J]
  U : J → Set Y
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  simple : ∀ i, SimplyConnectedSpace (U i)
  overlap : ∀ i j, U i ∩ U j = ∅ ∨ IsPathConnected (U i ∩ U j)
  g : ∀ i, C(↥(U i), ℝ)
  lifts : ∀ i x, ((g i x : ℝ) : Angle) = (p x.val).1
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i x y, g i x - g i y ≤ M

attribute [instance] GoodCover.finite

end WildKnot.Energy
