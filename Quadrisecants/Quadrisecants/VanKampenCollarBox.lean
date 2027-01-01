import Quadrisecants.VanKampenCollarSlice
import Quadrisecants.BoxBoundaryProduct
import Quadrisecants.CenteredArc

/-!
# Van Kampen for a convex box cut by an arc

The same radial injection of the punctured frontier works in every
ambient complement containing the punctured box. Its width may shrink
to zero at the deleted points.
-/

namespace Quadrisecants.Family
open Set CategoryTheory GrpCat VanKampen
open scoped ContinuousMap
noncomputable section

namespace BoxBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B K T U : Set E}

def intoBox (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (t : Height) :
    C(↥(frontier B \ K), ↥(B \ K)) :=
  CollarCover.toInside (collar op cv h0 cl ne) t

def intoExterior (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (sub : B \ K ⊆ T) (t : Height) :
    C(↥(frontier B \ K), ↥(T ∩ outer B K)) :=
  (ContinuousMap.inclusion (show (B \ K) ∩ outer B K ⊆ T ∩ outer B K from
    fun _ h => ⟨sub h.1,h.2⟩)).comp
      (CollarCover.slice (collar op cv h0 cl ne) t).toFun

variable (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (sub : B \ K ⊆ T)
    (t : Height) (z : ↥(frontier B \ K))

theorem intoBox_val : (intoBox op cv h0 cl ne t z).val = inward K z t := rfl

theorem intoExterior_val : (intoExterior op cv h0 cl ne sub t z).val = inward K z t := rfl

abbrev PushoutAt (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) (sub : B \ K ⊆ T)
    (t : Height) (z : ↥(frontier B \ K)) :=
  IsPushout
    (ofHom (FundamentalGroup.map (intoBox op cv h0 cl ne t) z))
    (ofHom (FundamentalGroup.map (intoExterior op cv h0 cl ne sub t) z))
    (ofHom (FundamentalGroup.map (ContinuousMap.inclusion sub)
      (intoBox op cv h0 cl ne t z)))
    (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
      (intoExterior op cv h0 cl ne sub t z)))

/-- This version only needs connectedness of the three complements.
In particular the deleted closed set need not be an arc. -/
theorem pushout (ot : IsOpen T) (off : T ⊆ Kᶜ)
    (ct : IsPathConnected T) (cb : IsPathConnected (B \ K))
    (cf : IsPathConnected (frontier B \ K)) :
    PushoutAt op cv h0 cl ne sub t z := by
  have ov := open_outer op cv h0 K
  have cov := off.trans (cover_outer op cv h0 cl ne)
  have meet := overlap_connected (collar op cv h0 cl ne) cf
  have C : CollarCover (B \ K) (outer B K) T :=
    ⟨op.sdiff cl,ov,sub,cov,cb,outside_connected (op.sdiff cl) ov ot sub cov ct meet,meet⟩
  exact C.pushout_slice (collar op cv h0 cl ne) t z

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem localSub (h : B ⊆ U) : B \ K ⊆ U \ K := fun _ hp => ⟨h hp.1,hp.2⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem globalSub : B \ K ⊆ Kᶜ := fun _ hp => hp.2

end BoxBoundary

open BoxBoundary

namespace ParamArc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K B T U : Set E}
    (A : ParamArc K) (hd : Module.finrank ℝ E = 3)
    (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B) (co : IsCompact (closure B))

include hd co in
theorem pushout_complement (sub : B \ K ⊆ T) (ot : IsOpen T) (off : T ⊆ Kᶜ)
    (ct : IsPathConnected T) (t : Height) (z : ↥(frontier B \ K)) :
    PushoutAt op cv h0 A.closed ⟨0,A.zero_mem⟩ sub t z :=
  BoxBoundary.pushout op cv h0 A.closed ⟨0,A.zero_mem⟩ sub t z ot off ct
    (A.path_connected hd op cv.isPreconnected ⟨0,h0⟩)
    (A.frontier_connected hd op cv ⟨0,h0⟩ co)

include hd co in
theorem pushout_local (sub : B ⊆ U) (ou : IsOpen U) (cu : IsPreconnected U)
    (t : Height) (z : ↥(frontier B \ K)) :
    PushoutAt op cv h0 A.closed ⟨0,A.zero_mem⟩ (localSub sub) t z :=
  A.pushout_complement hd op cv h0 co (localSub sub) (ou.sdiff A.closed)
    globalSub (A.path_connected hd ou cu ⟨0,sub h0⟩) t z

include hd co in
theorem pushout_global (t : Height) (z : ↥(frontier B \ K)) :
    PushoutAt op cv h0 A.closed ⟨0,A.zero_mem⟩ globalSub t z := by
  have ct := A.path_connected hd isOpen_univ isPreconnected_univ univ_nonempty
  rw [show (univ \ K) = Kᶜ by ext x; simp] at ct
  exact A.pushout_complement hd op cv h0 co globalSub A.closed.isOpen_compl
    (Subset.refl _) ct t z

end ParamArc
end
end Quadrisecants.Family
