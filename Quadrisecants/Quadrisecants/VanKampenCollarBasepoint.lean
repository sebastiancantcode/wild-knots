import Quadrisecants.VanKampenCollarBox

/-!
# Moving the basepoint of the inside and ambient groups

A path from the pushed-in surface to an arbitrary inside point also
gives a path in the ambient space. Both surface and exterior groups
keep their original basepoints.
-/

namespace Quadrisecants
open Set CategoryTheory GrpCat FundamentalGroup VanKampen
open scoped ContinuousMap
noncomputable section

theorem VanKampen.map_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath (p.map f.continuous) (FundamentalGroup.map f x u) =
    FundamentalGroup.map f y (fundamentalGroupMulEquivOfPath p u) := by
  apply End.ext
  exact ((FundamentalGroupoid.map f).map_conj
    ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm ⟦p⟧)
    u).symm

namespace Family.BoxBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B K T : Set E}

def basedInside (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (t : Height) (z : ↥(frontier B \ K))
    {o : ↥(B \ K)} (p : Path (intoBox op cv h0 cl ne t z) o) :
    FundamentalGroup ↥(frontier B \ K) z →* FundamentalGroup ↥(B \ K) o :=
  (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
    (FundamentalGroup.map (intoBox op cv h0 cl ne t) z)

def basedOutside (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (sub : B \ K ⊆ T)
    (t : Height) (z : ↥(frontier B \ K))
    {o : ↥(B \ K)} (p : Path (intoBox op cv h0 cl ne t z) o) :
    FundamentalGroup ↥(T ∩ outer B K) (intoExterior op cv h0 cl ne sub t z) →*
      FundamentalGroup T (ContinuousMap.inclusion sub o) :=
  (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion sub).continuous)).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
      (intoExterior op cv h0 cl ne sub t z))

theorem PushoutAt.rebase {op : IsOpen B} {cv : Convex ℝ B} {h0 : (0:E) ∈ B}
    {cl : IsClosed K} {ne : K.Nonempty} {sub : B \ K ⊆ T}
    {t : Height} {z : ↥(frontier B \ K)}
    (sq : PushoutAt op cv h0 cl ne sub t z)
    {o : ↥(B \ K)} (p : Path (intoBox op cv h0 cl ne t z) o) :
    IsPushout
      (ofHom (basedInside op cv h0 cl ne t z p))
      (ofHom (FundamentalGroup.map (intoExterior op cv h0 cl ne sub t) z))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion sub) o))
      (ofHom (basedOutside op cv h0 cl ne sub t z p)) := by
  apply sq.of_iso (Iso.refl _) (MulEquiv.toGrpIso (fundamentalGroupMulEquivOfPath p))
    (Iso.refl _) (MulEquiv.toGrpIso
      (fundamentalGroupMulEquivOfPath (p.map (ContinuousMap.inclusion sub).continuous)))
  · rfl
  · rfl
  · exact GrpCat.ext (VanKampen.map_conj (ContinuousMap.inclusion sub) p)
  · rfl

end Family.BoxBoundary
end
end Quadrisecants
