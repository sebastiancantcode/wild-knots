import Quadrisecants.FrameModule
import Quadrisecants.LocalLoops

/-!
# A crossed lift on the fundamental group

The same lifted crossed map is principal on the image of every based
open subset with a parallel section. No path connectedness of the
smaller subset is needed.
-/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective
noncomputable section

variable {Y ι R M N : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  [Ring R] (ρ : FundamentalGroup Y o →* R)
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup N] [Module R N] [Module ℚ N]
  (q : M →ₗ[R] N) {u : FundamentalGroup Y o → N} {b : ι → ι → Y → M}

/-- Lifting chart displacements produces an exact lift, with the fixed-point
condition recorded simultaneously on all relevant local subgroups. -/
theorem crossed_lift (op : ∀ i, IsOpen (U i)) (cv : ∀ y, ∃ i, y ∈ U i)
    (hu : Crossed ρ u)
    (L : Lifts id U (F.linear ρ M) (rationalMap q) (F.offset u) b) :
    ∃ z : FundamentalGroup Y o → M, Crossed ρ z ∧ (∀ g, q (z g) = u g) ∧
      ∀ W : Set Y, ∀ h : o ∈ W, (∃ t, Origin id U (F.linear ρ M) b W t) →
        ∃ n : M, ∀ g ∈ loopImage h, z g = principal ρ n g := by
  obtain ⟨i,hi⟩ := cv o
  have H := F.linear_system ρ M op cv
  have D := F.offset_system ρ op cv hu
  let T (g : FundamentalGroup Y o) := (H.affine L).transport (FundamentalGroup.toPath g) hi hi
  let z (g : FundamentalGroup Y o) := T g 0
  have formula (g : FundamentalGroup Y o) (v : M) : T g v = z g + ρ g • v := by
    have e := H.transport_affine L (FundamentalGroup.toPath g) hi hi 0 v
    rw [zero_add, F.linear_loop ρ M H g hi v] at e
    exact e
  refine ⟨z,?_,?_,?_⟩
  · intro g r
    have comp : z (g*r) = T g (z r) :=
      (H.affine L).transport_trans (FundamentalGroup.toPath r) (FundamentalGroup.toPath g)
        hi hi hi 0
    exact comp.trans (formula g (z r))
  · intro g
    have e := H.transport_project L D
      (fun a b y _ _ v => q.map_smul (ρ (F.change a b y)) v)
      (FundamentalGroup.toPath g) hi hi 0
    rw [map_zero, F.offset_loop ρ hu D g hi 0, smul_zero, add_zero] at e
    exact e
  · rintro W h ⟨s,hs⟩
    refine ⟨-s i o,?_⟩
    intro g hg
    obtain ⟨p,hp,e⟩ := (loopImage_iff h g).mp hg
    have fixed : T g (s i o) = s i o := by
      unfold T
      rw [← e]
      exact H.transport_origin L hs p hi hi hp
    rw [formula] at fixed
    rw [principal, sub_smul, one_smul, smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq fixed

end
end Quadrisecants.Trace.BasedFrame
