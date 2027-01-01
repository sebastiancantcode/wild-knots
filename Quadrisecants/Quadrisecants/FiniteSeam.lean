import Quadrisecants.FiniteModels
import Quadrisecants.GridExhausts
import Quadrisecants.GridDuality

/-! The actual two open subsets in the box and their common basepoint.
The change of basepoint on the inside is undone before realizing
loops, and is restored on the ambient complement. -/
namespace Quadrisecants.Family.LocalBox
open Set Metric VanKampen BoxBoundary FundamentalGroup LiftedSplit.Grid
open scoped ContinuousMap
noncomputable section
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {δ : ℝ} (C : LocalBox L δ)

abbrev outside := C.target ∩ outer C.D.B L

theorem outside_cover : C.O ∪ C.outside = C.target := by
  apply Subset.antisymm (union_subset C.e inter_subset_left)
  intro x hx
  rcases cover_outer C.D.op C.D.convex C.D.zero_mem C.A.closed
    ⟨0,C.A.zero_mem⟩ hx.2 with h|h
  · exact Or.inl h
  · exact Or.inr ⟨hx,h⟩

theorem outside_open : IsOpen C.outside :=
  (isOpen_ball.sdiff C.A.closed).inter (open_outer C.D.op C.D.convex C.D.zero_mem L)

theorem seam_eq : C.O ∩ outer C.D.B L = C.O ∩ C.outside :=
  Subset.antisymm (fun _ h => ⟨h.1,C.e h.1,h.2⟩) (fun _ h => ⟨h.1,h.2.2⟩)

def seam (t : Height) : C.punctured ≃ₕ ↥(C.O ∩ C.outside) :=
  (CollarCover.slice (collar C.D.op C.D.convex C.D.zero_mem C.A.closed
    ⟨0,C.A.zero_mem⟩) t).trans (Homeomorph.setCongr C.seam_eq).toHomotopyEquiv

variable (t : Height) (z : C.punctured)

abbrev fromSeam := intoExterior C.D.op C.D.convex C.D.zero_mem C.A.closed
  ⟨0,C.A.zero_mem⟩ C.e t

theorem seam_inside (g : FundamentalGroup C.punctured z) :
    FundamentalGroup.map (ContinuousMap.inclusion (show C.O ∩ C.outside ⊆ C.O from inter_subset_left)) (C.seam t z) (induced (C.seam t) z g) = C.surface t z g := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind
  rfl

theorem seam_outside (g : FundamentalGroup C.punctured z) :
    FundamentalGroup.map (ContinuousMap.inclusion (show C.O ∩ C.outside ⊆ C.outside from inter_subset_right)) (C.seam t z) (induced (C.seam t) z g) =
        FundamentalGroup.map (C.fromSeam t) z g := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind
  rfl

variable [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
include hd

theorem seam_connected : IsPathConnected (C.O ∩ C.outside) := by
  rw [← C.seam_eq]
  exact overlap_connected (collar C.D.op C.D.convex C.D.zero_mem C.A.closed
    ⟨0,C.A.zero_mem⟩) (C.A.frontier_connected hd C.D.op C.D.convex ⟨0,C.D.zero_mem⟩ C.D.comp)

theorem exhausts (e : E ≃L[ℝ] Space) : Twist.Exhausts (e.symm ⁻¹' C.target) := by
  have pc : IsPreconnected L := by
    rw [← C.A.image]
    exact isPreconnected_Icc.image _ C.A.cont
  have last : C.A.k C.A.b ∈ L := by
    exact C.A.image.subset (mem_image_of_mem _ (right_mem_Icc.mpr (C.A.base.1.trans C.A.base.2)))
  exact Twist.exhausts_cut hd C.pos e C.A.closed pc last
    (fun h => C.last (ball_subset_closedBall h))

end
end Quadrisecants.Family.LocalBox
