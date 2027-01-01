import Quadrisecants.VanKampenCollarBasepoint

/-!
# Two open covers with the same inside and overlap

An open set in the whole complement can serve as the outside for
both cuts, by restriction to the ball in the local cut. The basepoint
on the inside may be moved along a path from the overlap. Only the
inside and the ambient groups change basepoints.
-/

namespace Quadrisecants
open Set Metric CategoryTheory GrpCat FundamentalGroup
noncomputable section

universe u

namespace VanKampen.CollarCover
variable {X : Type u} [TopologicalSpace X] {O V T : Set X}
    (D : CollarCover O V T) (x : ↥(O ∩ V))

abbrev firstPoint : O := ContinuousMap.inclusion inter_subset_left (point x.property.1 x.property.2)

abbrev secondMap (D : CollarCover O V T) :=
  ContinuousMap.inclusion (show O ∩ V ⊆ T ∩ V from fun _ h => ⟨D.sub h.1,h.2⟩)

variable {o : O} (p : Path (firstPoint x) o)

def firstLeg :=
  (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x)

def lastLeg (D : CollarCover O V T) (x : ↥(O ∩ V)) {o : O} (p : Path (firstPoint x) o) :=
  (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion D.sub).continuous)).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (D.secondMap x))

theorem pushout_along :
    IsPushout
      (ofHom (firstLeg x p))
      (ofHom (FundamentalGroup.map D.secondMap x))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion D.sub) o))
      (ofHom (D.lastLeg x p)) := by
  have sq : IsPushout
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x))
      (ofHom (FundamentalGroup.map D.secondMap x))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion D.sub) (firstPoint x)))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (D.secondMap x))) :=
    D.pushout x.property.1 x.property.2
  apply sq.of_iso
    (Iso.refl _) (MulEquiv.toGrpIso (fundamentalGroupMulEquivOfPath p))
    (Iso.refl _) (MulEquiv.toGrpIso
      (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion D.sub).continuous)))
  · rfl
  · rfl
  · exact GrpCat.ext (map_conj (ContinuousMap.inclusion D.sub) p)
  · rfl

end VanKampen.CollarCover

namespace Family
open VanKampen
variable {E : Type u} [NormedAddCommGroup E]
    {L B V : Set E} {R : ℝ} {A : ParamArc L}

/-- A finite cut in an arc complement. Its inside need not be convex
and the overlap need not come from a chosen product collar. -/
structure OpenCut (A : ParamArc L) (R : ℝ) (B V : Set E) : Prop where
  pos : 0 < R
  out : ∃ p ∈ L, p ∉ ball (0 : E) R
  op : IsOpen B
  ov : IsOpen V
  sub : B ⊆ ball (0 : E) R
  cover : (B \ L) ∪ V = univ \ L
  inside : IsPathConnected (B \ L)
  meet : IsPathConnected ((B \ L) ∩ V)
  near : IsPathConnected ((ball (0 : E) R \ L) ∩ V)
  whole : IsPathConnected V
  free : ∀ x : ↥((B \ L) ∩ V), ∃ T : Type u, Nonempty (FundamentalGroup _ x ≃* FreeGroup T)
  fg : ∀ x : ↥((B \ L) ∩ V), Group.FG (FundamentalGroup _ x)

namespace OpenCut
variable (C : OpenCut A R B V)

abbrev e (C : OpenCut A R B V) : B \ L ⊆ ball (0 : E) R \ L :=
  fun _ h => ⟨C.sub h.1,h.2⟩

abbrev φ (o : ↥(B \ L)) := FundamentalGroup.map (ContinuousMap.inclusion C.e) o
abbrev Γ (o : ↥(B \ L)) := FundamentalGroup ↥(ball (0 : E) R \ L) (ContinuousMap.inclusion C.e o)

include C

theorem localCover : CollarCover (B \ L) V (ball (0 : E) R \ L) := by
  refine ⟨C.op.sdiff A.closed,C.ov,C.e,?_,C.inside,C.near,C.meet⟩
  rw [C.cover]
  exact fun _ h => ⟨mem_univ _,h.2⟩

theorem wholeCover : CollarCover (B \ L) V (univ \ L) := by
  refine ⟨C.op.sdiff A.closed,C.ov,fun _ h => ⟨mem_univ _,h.2⟩,C.cover.symm.subset,
    C.inside,?_,C.meet⟩
  rw [← C.cover, inter_eq_self_of_subset_right subset_union_right]
  exact C.whole

end OpenCut
end Family
end
end Quadrisecants
