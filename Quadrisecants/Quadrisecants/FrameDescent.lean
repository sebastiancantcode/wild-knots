import Quadrisecants.FrameLift
import Quadrisecants.MovingTransfer

/-! Transfer gives a crossed homomorphism on the actual fundamental
group of the base. The principal restrictions concern the image
subgroups of maps induced by inclusion. -/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective
noncomputable section

variable {X Y ι R M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyPathConnectedSpace Y] {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  [Ring R] (ρ : FundamentalGroup Y o →* R)
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup N] [Module R N] [Module ℚ N]
  (q : M →ₗ[R] N) {u : FundamentalGroup Y o → N} {f : X → Y}

abbrev Above (f : X → Y) (u : FundamentalGroup Y o → N) :=
  Atlas f U (F.linear ρ M) (rationalMap q) (F.offset u)

/-- The chart refinement in affine descent does not change the based
monodromy, since the refined charts inherit their base paths. -/
theorem of_descent (hu : Crossed ρ u) {A : F.Above ρ q f u} (ha : Descends A) :
    ∃ z : FundamentalGroup Y o → M, Crossed ρ z ∧ (∀ g, q (z g) = u g) ∧
      ∀ W : Set Y, IsOpen W → ∀ h : o ∈ W, Nonempty (A.Trivial W) →
        ∃ n : M, ∀ g ∈ loopImage h, z g = principal ρ n g := by
  obtain ⟨i,V,hV,b,L,hw⟩ := ha
  let F' := F.refineFrame (V := V) i (fun a => (hV a).2.2)
  obtain ⟨z,hz,eq,loc⟩ := F'.crossed_lift ρ q (b := b) (fun a => (hV a).1)
    (fun a => ⟨a,(hV a).2.1⟩) hu L
  exact ⟨z,hz,eq,fun W op h t => loc W h (hw W op t)⟩

omit [LocallyPathConnectedSpace Y] in
theorem descent_of_cuts [T2Space X] (A : F.Above ρ q f u) (hf : IsProperMap f)
    (D : LocalIndex f) {r s : X → ℝ} (cr : Continuous r) (cs : Continuous s)
    (nc : ∀ y, Fiber.NoCorner (f ⁻¹' {y}) r s) :
    Descends A :=
  A.descend hf D.surjective cr cs nc D

end
end Quadrisecants.Trace.BasedFrame
