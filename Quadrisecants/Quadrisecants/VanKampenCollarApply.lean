import Quadrisecants.VanKampenCollarBox
import Quadrisecants.BoxContraction
import Quadrisecants.ArcDuality

/-!
# Both group pushouts of a local secant box

The inside and the pushing map of the frontier are literally the same
in the round neighborhood and in the whole space. The two exterior
groups may differ. Duality in the whole space kills all characters.
-/

namespace Quadrisecants.Family
open Set Metric Trace SupportDrop LiftedPaths CutLabels VanKampen BoxBoundary
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {δ : ℝ}

theorem ArcDuality.acyclic_univ {A : ParamArc L} (D : ArcDuality A) (x : ↥(univ \ L)) :
    Subsingleton (Group.Abelianization (FundamentalGroup ↥(univ \ L) x)) := by
  apply D.acyclic (ArcDuality.full A isOpen_univ (convex_univ)) x
  exact eq_empty_of_forall_notMem fun _ h => h.2 (mem_univ _)

namespace LocalBox

variable (C : LocalBox L δ)

abbrev punctured := frontier C.D.B \ L

abbrev radial (t : Height) := intoBox C.D.op C.D.convex C.D.zero_mem C.A.closed
  ⟨0,C.A.zero_mem⟩ t

abbrev surface (t : Height) (z : C.punctured) := FundamentalGroup.map (C.radial t) z

variable [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
    (t : Height) (z : C.punctured)

include hd in
theorem local_pushout :
    PushoutAt C.D.op C.D.convex C.D.zero_mem C.A.closed ⟨0,C.A.zero_mem⟩ C.e t z :=
  C.A.pushout_local hd C.D.op C.D.convex C.D.zero_mem C.D.comp C.D.sub isOpen_ball
    (convex_ball _ _).isPreconnected t z

include hd in
theorem whole_pushout :
    PushoutAt C.D.op C.D.convex C.D.zero_mem C.A.closed ⟨0,C.A.zero_mem⟩
      (localSub (subset_univ _)) t z :=
  C.A.pushout_local hd C.D.op C.D.convex C.D.zero_mem C.D.comp (subset_univ _)
    isOpen_univ isPreconnected_univ t z

include hd in
theorem surface_surjective (D : ArcDuality C.A) :
    Function.Surjective (Group.Abelianization.map (C.surface t z)) :=
  abelianization_surjective_of_isPushout (C.whole_pushout hd t z) (D.acyclic_univ _)

set_option maxHeartbeats 1200000 in
include hd in
theorem finite_range (D : ArcDuality C.A) (fg : (C.surface t z).range.FG)
    (ind : LocallyIndicable (C.Γ (C.radial t z)))
    (lift : KernelPeriods (C.φ (C.radial t z)))
    (tree : TreeInput (FundamentalGroup C.O (C.radial t z)) (C.φ (C.radial t z)).range) :
    Group.FG (C.φ (C.radial t z)).range := by
  let o := C.radial t z
  have op : IsOpen C.O := C.D.op.sdiff C.A.closed
  let _ : PathConnectedSpace ↥C.O := isPathConnected_iff_pathConnectedSpace.mp
    (C.A.path_connected hd C.D.op C.D.convex.isPreconnected ⟨0,C.D.zero_mem⟩)
  let _ : LocallyPathConnectedSpace ↥C.O := op.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (C.D.patch.Domain C.O) :=
    (C.D.moving.open_source C.D.sub_ball op).locallyPathConnectedSpace
  obtain ⟨V,⟨F⟩,ov,cv⟩ := BasedFrame.open_cover op o
  let P := C.D.patch.presentation_of_kernel F o C.e C.A.closed ov cv lift
  exact C.D.moving.finite_range_of_pushouts C.D.unmarked C.D.coord C.D.sub_ball F P
    (C.local_pushout hd t z) (C.whole_pushout hd t z) (D.acyclic_univ _) fg
    (ind.subgroup _) tree

end LocalBox
end
end Quadrisecants.Family
