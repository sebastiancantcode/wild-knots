import Quadrisecants.LiftedPaths
import Quadrisecants.AffinePeriodDeck
import Quadrisecants.OneLift

/-! Pulling a crossed map up to the full preimage. A sheet h gives
parallel coordinates by applying the inverse of its linear action. -/

namespace Quadrisecants.LiftedPaths
open CategoryTheory Trace Projective AffinePeriod
noncomputable section

variable {Y ι Γ R E M : Type*} [TopologicalSpace Y] {o : Y} {U : ι → Set Y}
  [Group Γ] [Ring R] [AddCommGroup E] [Module R E] [Module ℚ E]
  [AddCommGroup M] [Module R M] [Module ℚ M]
  (F : BasedFrame o U) (k : ι) (φ : FundamentalGroup Y o →* Γ) (L : Γ →* R)
  (q : E →ₗ[R] M) {u : FundamentalGroup Y o → M} (hu : Crossed (L.comp φ) u)

def act (V : Type*) [AddCommGroup V] [Module R V] [Module ℚ V] (a : Γ) : V ≃ₗ[ℚ] V where
  toLinearMap := linearAction V (L a)
  invFun v := L a⁻¹ • v
  left_inv v := by
    change L a⁻¹ • L a • v = v
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv v := by
    change L a • L a⁻¹ • v = v
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

omit [Module ℚ E] [Module ℚ M] in
theorem compat {x y : Point F k φ} (p : x ⟶ y) :
    L y.h⁻¹ * (L.comp φ) (F.word (path p) k k) = L x.h⁻¹ := by
  rw [MonoidHom.comp_apply, ← map_mul, ← endpoint p, mul_inv_rev, inv_mul_cancel_right]

/-- The open path displacement, expressed in the parallel frame at its endpoint. -/
def transport : Transport (Point F k φ) M where
  shift {x y} p := L y.h⁻¹ • u (F.word (path p) k k)
  comp p r := by
    rw [comp_path, F.word_trans _ _ k k k, hu, smul_add, ← mul_smul,
      compat F k φ L r, add_comm]

/-- The affine deck comparison of the given torsor is linear in these
coordinates. Its pullback origin at each point is zero. -/
def action (a : Γ) : Deck (rationalMap q) (transport F k φ L hu) where
  F := deck F k φ a
  LE := act L E a
  LM := act L M a
  compat v := q.map_smul (L a) v
  d _ := 0
  comm {x y} p := by
    rw [add_zero, zero_add]
    change L a • L y.h⁻¹ • u (F.word (path p) k k) =
      L (y.h * a⁻¹)⁻¹ • u (F.word (path p) k k)
    rw [mul_inv_rev, inv_inv, map_mul, mul_smul]

end
end Quadrisecants.LiftedPaths
