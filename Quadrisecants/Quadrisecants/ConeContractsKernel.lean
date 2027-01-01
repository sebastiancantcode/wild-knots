import Quadrisecants.ConeContractsLift

/-!
# Lifting periods from the kernel of the ambient homomorphism

A lifted loop has word in the kernel. Conjugation covariance of the
period on these words gives cyclic invariance in the lifted groupoid,
including when the two ends of the cut path are on different sheets.
-/

namespace Quadrisecants.LiftedPaths
open CategoryTheory Trace Projective AffinePeriod
noncomputable section

/-- The values off the kernel are irrelevant. -/
structure KernelPeriods {G Γ : Type*} [Group G] [Group Γ] (φ : G →* Γ) where
  z : G → G →₀ MonoidAlgebra ℚ Γ
  add : ∀ g h, φ g = 1 → φ h = 1 → z (g * h) = z g + z h
  projects : ∀ g, φ g = 1 → (relations (CutLabels.rho φ)).mkQ (z g) = d (CutLabels.rho φ) g
  conj : ∀ g h, φ h = 1 → z (g * h * g⁻¹) = CutLabels.rho φ g • z h

variable {Y ι Γ : Type*} [TopologicalSpace Y] {o : Y} {V : ι → Set Y}
  [Group Γ] {F : BasedFrame o V} {k : ι} {φ : FundamentalGroup Y o →* Γ}

theorem loop_kernel {x : Point F k φ} (p : x ⟶ x) :
    φ (F.word (path p) k k) = 1 :=
  mul_right_cancel ((endpoint p).trans (one_mul x.h).symm)

namespace KernelPeriods

variable (B : KernelPeriods φ) (F k)
local notation "L" => (MonoidAlgebra.of ℚ Γ)

/-- Use the inverse sheet action to put the lift in parallel coordinates. -/
def period : Period (Point F k φ) (FundamentalGroup Y o →₀ MonoidAlgebra ℚ Γ) where
  loop {x} p := L x.h⁻¹ • B.z (F.word (path p) k k)
  add p r := by
    rw [comp_path, F.word_trans _ _ k k k, B.add _ _ (loop_kernel r) (loop_kernel p),
      smul_add, add_comm]
  cyclic p r := by
    have hc := B.conj (F.word (path p) k k) _ (loop_kernel (p ≫ r))
    rw [comp_path, F.word_trans _ _ k k k, ← mul_assoc, mul_inv_cancel_right] at hc
    rw [comp_path, comp_path, F.word_trans _ _ k k k, F.word_trans _ _ k k k, hc,
      ← mul_smul, compat F k φ L p]

def lifted : LiftedPeriods F k φ where
  β := B.period F k
  projects {x} p := by
    change (relations (CutLabels.rho φ)).mkQ (L x.h⁻¹ • B.z (F.word (path p) k k)) =
      L x.h⁻¹ • d (CutLabels.rho φ) (F.word (path p) k k)
    rw [map_smul, B.projects _ (loop_kernel p)]
  equivariant a {x} p := by
    change L (x.h * a⁻¹)⁻¹ • B.z (F.word (path p) k k) =
      L a • L x.h⁻¹ • B.z (F.word (path p) k k)
    rw [mul_inv_rev, inv_inv, map_mul, mul_smul]

end KernelPeriods
end
end Quadrisecants.LiftedPaths
