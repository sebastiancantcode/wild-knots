import Quadrisecants.FrameAction
import Quadrisecants.OneLift
import Quadrisecants.AffinePathLift

/-! Coordinates on the coefficient modules for a crossed homomorphism. -/

namespace Quadrisecants.Trace.BasedFrame

open Set Projective
noncomputable section
variable {Y ι R : Type*} [TopologicalSpace Y] {o : Y} {U : ι → Set Y}
  (F : BasedFrame o U) [Ring R] (ρ : FundamentalGroup Y o →* R)
  (M : Type*) [AddCommGroup M] [Module R M] [Module ℚ M]

def linear (i j : ι) (y : Y) : M →ₗ[ℚ] M := linearAction M (ρ (F.change i j y))

def offset {N : Type*} (u : FundamentalGroup Y o → N) (i j : ι) (y : Y) :=
  u (F.change i j y)

theorem linear_system [LocallyPathConnectedSpace Y] (op : ∀ i, IsOpen (U i))
    (cv : ∀ y, ∃ i, y ∈ U i) : System U (fun i j y => ⇑(F.linear ρ M i j y)) :=
  F.system (fun g v => ρ g • v) (by simp) (by simp [mul_smul]) op cv

theorem linear_loop (H : System U (fun i j y => ⇑(F.linear ρ M i j y)))
    (g : FundamentalGroup Y o) {i} (hi : o ∈ U i) (v : M) :
    H.transport (FundamentalGroup.toPath g) hi hi v = ρ g • v :=
  F.transport_loop (fun g v => ρ g • v) (by simp) (by simp [mul_smul]) H g hi v

variable {N : Type*} [AddCommGroup N] [Module R N] [Module ℚ N]
  {u : FundamentalGroup Y o → N}

omit [Module ℚ N] in
theorem affine_one (hu : Crossed ρ u) (v : N) : u 1 + ρ 1 • v = v := by
  have e := hu 1 1
  simp only [one_mul,map_one,one_smul] at e
  rw [show u 1 = 0 from add_left_cancel (e.symm.trans (add_zero _).symm),map_one,one_smul,zero_add]

omit [Module ℚ N] in
theorem affine_mul (hu : Crossed ρ u) (g h : FundamentalGroup Y o) (v : N) :
    u (g*h) + ρ (g*h) • v = u g + ρ g • (u h + ρ h • v) := by
  rw [hu g h, map_mul, mul_smul, smul_add, add_assoc]

theorem offset_system [LocallyPathConnectedSpace Y] (op : ∀ i, IsOpen (U i))
    (cv : ∀ y, ∃ i, y ∈ U i) (hu : Crossed ρ u) :
    System U (affineChange (F.linear ρ N) (F.offset u)) :=
  F.system (fun g v => u g + ρ g • v) (affine_one ρ hu) (affine_mul ρ hu) op cv

theorem offset_loop (hu : Crossed ρ u)
    (D : System U (affineChange (F.linear ρ N) (F.offset u)))
    (g : FundamentalGroup Y o) {i} (hi : o ∈ U i) (v : N) :
    D.transport (FundamentalGroup.toPath g) hi hi v = u g + ρ g • v :=
  F.transport_loop (fun g v => u g + ρ g • v) (affine_one ρ hu) (affine_mul ρ hu) D g hi v

end
end Quadrisecants.Trace.BasedFrame
