import Quadrisecants.GridBox
import Quadrisecants.FiniteCenter
import Quadrisecants.EndCollarFlat
import Quadrisecants.OpenCutRange

/-!
# Finite containment at interior points of an arc

The finite-cut argument only needs one moving secant family. Its
columns need not have a common cone of directions. The cut has an
open overlap with free, finitely generated fundamental group.
-/
namespace Quadrisecants
open Set Metric Family Wild Local Face EndCollar SupportDrop CutLabels
noncomputable section
universe u

/-- The group action input, only for locally indicable groups. -/
def TreeForIndicable : Prop :=
  ∀ (G H : Type u) [Group H], LocallyIndicable H → TreeInput G H

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SmallCuts (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ {L : Set E} (A : ParamArc L), A.p ∈ Ioo A.a A.b →
    (∀ c d, A.a ≤ c → d ≤ A.b → c < d → ∃ t ∈ Ioo c d, FlatAt L (A.k t)) →
    ∀ R : ℝ, 0 < R → (∃ p ∈ L, p ∉ ball (0:E) R) →
    ∀ ε : ℝ, 0 < ε → ∃ B V : Set E, OpenCut A R B V ∧ (0:E) ∈ B ∧ B ⊆ ball 0 ε

variable [FiniteDimensional ℝ E] [Nontrivial E] (hd : Module.finrank ℝ E = 3)
    (disk : DiskTheorem (sphere (0:E) 1)) (ind : Indicate.GridCriterion)
    (cannon : CannonCriterion E) (tree : TreeForIndicable.{u}) (cuts : SmallCuts E)

include hd disk ind cannon tree cuts

set_option maxHeartbeats 1600000 in
theorem Family.ParamArc.finite_center {L : Set E} (A : ParamArc L)
    (hp : A.p ∈ Ioo A.a A.b) (hm : marked L = ∅) : FiniteAt L 0 := by
  by_cases flat : FlatAt L 0
  · exact finiteAt_of_flat hd A.zero_mem flat
  obtain ⟨w,⟨coord⟩⟩ := A.window disk hd hp hm flat
  have dense (c d) (s : A.a ≤ c) (t : d ≤ A.b) (lt : c < d) :
      ∃ z ∈ Ioo c d, FlatAt L (A.k z) := by
    have m : marked (A.k '' Icc A.a A.b) = ∅ := by rwa [A.image]
    have h := flat_of_grid hd disk ind cannon A.cont A.inj m s t lt
    rwa [A.image] at h
  apply finiteAt_of_regions
  intro δ hδ
  obtain ⟨R,pos,lt,last,_⟩ := A.avoid_ends hp.2 hδ
  have out : ∃ x ∈ L, x ∉ ball (0:E) R :=
    ⟨A.k A.b,A.image.subset (mem_image_of_mem _ (right_mem_Icc.mpr
      (A.base.1.trans A.base.2))),fun h => last (ball_subset_closedBall h)⟩
  obtain ⟨P⟩ := w.patch A.closed A.zero_mem hm isOpen_ball (mem_ball_self pos) inter_subset_right
  obtain ⟨ε,m⟩ := P.moving
  obtain ⟨B,V,C,mem,s⟩ := cuts A hp dense R pos out ε m.size.1
  refine ⟨B,ball 0 R,mem_interior_iff_mem_nhds.mpr (C.op.mem_nhds mem),ball_subset_ball lt.le,C.e,?_⟩
  intro o
  have hi := Indicate.of_cut hd ind A pos out (ContinuousMap.inclusion C.e o)
  exact C.finite_range hd m hm coord (sdiff_subset.trans s) o hi
    (tree _ _ (hi.subgroup _))

theorem Wild.finite_interior {f : ℝ → E} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hm : marked (f '' Icc a b) = ∅) (ht : t ∈ Ioo a b) :
    FiniteAt (f '' Icc a b) (f t) := by
  let A := ParamArc.centered (Ioo_subset_Icc_self ht) hf hi
  exact FiniteAt.of_centered
    (A.finite_center hd disk ind cannon tree cuts ht (marked_sub hm (f t)))

end
end Quadrisecants
