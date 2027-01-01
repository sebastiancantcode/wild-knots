import Quadrisecants.FiniteBox
import Quadrisecants.ArcIntegral
import Quadrisecants.IndicateCut

/-!
# The local box condition from a finite cubical group criterion

Both homology in the complement and the equivariant period lift use
subdivision of the same dyadic lattice. The planar disk hypothesis is
used for the free fundamental group of the punctured frontier.
-/
namespace Quadrisecants
open Set Metric Trace Family Wild Local Face LiftedPaths SupportDrop
noncomputable section
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
    (disk : DiskTheorem (sphere (0:E) 1)) (ind : Indicate.GridCriterion)

namespace Family.LocalBox
variable {L : Set E} {δ : ℝ} (C : LocalBox L δ)
include hd ind

theorem indicable (o : C.O) : LocallyIndicable (C.Γ o) := by
  have last : C.A.k C.A.b ∈ L :=
    C.A.image.subset (mem_image_of_mem _ (right_mem_Icc.mpr (C.A.base.1.trans C.A.base.2)))
  exact Indicate.of_cut hd ind C.A C.pos
    ⟨_,last,fun h => C.last (ball_subset_closedBall h)⟩ (ContinuousMap.inclusion C.e o)

include disk

theorem kernel_of_grid (o : C.O) : Nonempty (KernelPeriods (C.φ o)) :=
  C.periods_of_finite hd disk (C.finite_models hd) o (C.indicable hd ind o)

theorem abelian_of_grid : AbelianIn C.inclusion :=
  C.abelian_of_duality hd (C.A.duality hd).some (C.indicable hd ind)
    (C.kernel_of_grid hd disk ind)

end Family.LocalBox

include hd disk ind

theorem Family.box_condition_of_grid : BoxCondition E :=
  fun {_ _} C => C.abelian_of_grid hd disk ind

theorem Wild.flat_of_grid [Nontrivial E] (cannon : CannonCriterion E)
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hm : marked (f '' Icc a b) = ∅)
    {c d : ℝ} (hc : a ≤ c) (hd' : d ≤ b) (lt : c < d) :
    ∃ t ∈ Ioo c d, FlatAt (f '' Icc a b) (f t) :=
  flat_in_every_interval disk hd (box_condition_of_grid hd disk ind) cannon hf hi hm hc hd' lt

end
end Quadrisecants
