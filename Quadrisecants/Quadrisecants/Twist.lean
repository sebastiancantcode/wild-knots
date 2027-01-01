import Quadrisecants.Support

/-!
# Central Laurent coefficients in the rank-one argument

The variable is central, but the coefficients need not commute.
The weighted additive functional below implements the finite telescoping
step over arbitrary rings. Augmentation is used only in the source ring.
-/

namespace Quadrisecants.Twist

noncomputable section

open AddMonoidAlgebra

section Weighted

variable {R S U : Type*} [Ring R] [Ring S] [Ring U]

/-- Weight the coefficient of t^j on the left by m^(-j) and sum.
This map is additive. Multiplicativity is neither needed nor assumed. -/
def weighted (m : Rˣ) : AddMonoidAlgebra R ℤ →+ R :=
  (Finsupp.liftAddHom fun j : ℤ => AddMonoidHom.mulLeft (↑(m ^ (-j)) : R)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem weighted_single (m : Rˣ) (j : ℤ) (x : R) :
    weighted m (single j x) = ↑(m ^ (-j)) * x := by
  change Finsupp.liftAddHom _ (Finsupp.single j x) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem weighted_map (f : R →+* S) (m : Rˣ) (x : AddMonoidAlgebra R ℤ) :
    weighted (Units.map f.toMonoidHom m) (mapRingHom ℤ f x) = f (weighted m x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single j a =>
      rw [mapRingHom_single, weighted_single, weighted_single, ← map_zpow, Units.coe_map, map_mul]
      rfl

/-- The coefficient recurrence used in the proof. -/
theorem factor_coeff (m : R) {x c : AddMonoidAlgebra R ℤ}
    (h : x = (single 1 m - 1) * c) (j : ℤ) :
    x.coeff j = m * c.coeff (j - 1) - c.coeff j := by
  rw [h, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply,
    add_comm (-1 : ℤ) j, sub_eq_add_neg j 1]

/-- Every finite Laurent multiple of m t - 1 has zero weighted sum. -/
theorem telescope (m : Rˣ) (c : AddMonoidAlgebra R ℤ) :
    weighted m ((single 1 (m : R) - 1) * c) = 0 := by
  rw [sub_mul, one_mul, map_sub, sub_eq_zero]
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => rw [mul_zero]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | single j a =>
      rw [single_mul_single, weighted_single, weighted_single, ← mul_assoc, ← Units.val_mul]
      rw [show m ^ (-(1 + j)) * m = m ^ (-j) by
        rw [← zpow_add_one, neg_add_rev, add_assoc, neg_add_cancel, add_zero]]

/-- A factorization over S descends to a vanishing statement in U, even
when there is no augmentation on S. -/
theorem augmentation_zero (ι : R →+* S) (hi : Function.Injective ι)
    (ε : R →+* U) (m : Rˣ) (hm : ε m = 1)
    {x : AddMonoidAlgebra R ℤ} {c : AddMonoidAlgebra S ℤ}
    (h : mapRingHom ℤ ι x = (single 1 (ι m) - 1) * c) :
    ε (weighted 1 x) = 0 := by
  have hw : weighted m x = 0 := by
    apply hi
    rw [← weighted_map, h, map_zero]
    exact telescope (Units.map ι.toMonoidHom m) c
  have hm' : Units.map ε.toMonoidHom m = 1 := Units.ext hm
  have he := weighted_map ε m x
  rw [hm', hw, map_zero] at he
  rw [← weighted_map, map_one]
  exact he

end Weighted

section Group

variable {k H : Type*} [CommRing k] [Group H]

/-- The group map g ↦ g t^(λ g). -/
def onGroup (k : Type*) [CommRing k] (l : H →* Multiplicative ℤ) :
    H →* AddMonoidAlgebra (MonoidAlgebra k H) ℤ where
  toFun g := single (l g).toAdd (MonoidAlgebra.of k H g)
  map_one' := by rw [map_one l, map_one (MonoidAlgebra.of k H)]; rfl
  map_mul' g h := by rw [map_mul l, map_mul (MonoidAlgebra.of k H), single_mul_single]; rfl

/-- Twist the group algebra by the integral character l. -/
def twist (k : Type*) [CommRing k] (l : H →* Multiplicative ℤ) :
    MonoidAlgebra k H →+* AddMonoidAlgebra (MonoidAlgebra k H) ℤ :=
  (MonoidAlgebra.lift k _ H (onGroup k l)).toRingHom

theorem twist_single (l : H →* Multiplicative ℤ) (g : H) (r : k) :
    twist k l (MonoidAlgebra.single g r) = single (l g).toAdd (MonoidAlgebra.single g r) := by
  simp [twist, MonoidAlgebra.lift_single, onGroup, MonoidAlgebra.of_apply]

theorem untwist (l : H →* Multiplicative ℤ) (x : MonoidAlgebra k H) :
    weighted 1 (twist k l x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g r => simp [twist_single, weighted_single]

end Group

end

end Quadrisecants.Twist
