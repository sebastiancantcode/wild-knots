import Quadrisecants.EndCollarSlice
import Quadrisecants.EndCollarCompact
import Quadrisecants.CannonLocal

/-!
# Small loops near a missing boundary

The placement of the surviving part of the compactification is an
embedding in the original Hausdorff space. Only the points outside a
compact obstruction must land in the target. The collar is shrunk
after choosing the obstruction.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Trace unitInterval
noncomputable section

theorem abelian_between {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U V : Set Y} {f : X → Y} (e : IsEmbedding f) (ab : AbelianLoops X)
    (left : U ⊆ range f) (right : range f ⊆ V) : AbelianIn (left.trans right) := by
  choose j hj using fun x : U => left x.property
  have eq : f ∘ j = (Subtype.val : U → Y) := funext hj
  let a : C(↥U,X) := ⟨j,e.continuous_iff.mpr (by rw [eq]; exact continuous_subtype_val)⟩
  let b : C(X,↥V) := ⟨fun x => ⟨f x,right (mem_range_self x)⟩,e.continuous.subtype_mk _⟩
  have h : ContinuousMap.inclusion (left.trans right) = b.comp a :=
    ContinuousMap.ext fun x => Subtype.ext (hj x).symm
  unfold AbelianIn
  rw [h]
  exact (ab.image b).pre a

variable {E N P : Type*} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace P]
    {K U : Set E} {p : E}

/-- A collar in a compactification of a subset of the complement near
the chosen point. The spatial map need not extend across the missing set. -/
structure Chart (N P : Type*) [TopologicalSpace N] [TopologicalSpace P]
    (K : Set E) (p : E) (U : Set E) where
  Λ : Set N
  place : ↥Λᶜ → E
  embedded : IsEmbedding place
  absent : p ∉ range place
  covers : ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W \ K ⊆ range place
  D : Set N
  compact : IsCompact D
  outside : ∀ x : ↥Λᶜ, x.val ∉ D → place x ∈ U
  c : C(P × I,N)
  inj : Function.Injective c
  near : Λ ⊆ interior (range c)
  free : ∀ q : P × I, 0 < q.2 → c q ∉ Λ
  bottom : ∀ z : P, c (z,0) ∉ D

namespace Chart
variable (C : Chart N P K p U)

def includeSlab (h : I) : ↥(slab C.c C.Λ h) → ↥C.Λᶜ :=
  fun x => ⟨C.c x.val,x.property.2⟩

def spatial (h : I) := C.place ∘ C.includeSlab h

variable [CompactSpace N] [T2Space N] [CompactSpace P]

omit [CompactSpace N] in
theorem spatial_embedding (h : I) : IsEmbedding (C.spatial h) :=
  C.embedded.comp (IsEmbedding.subtypeVal.of_comp_iff.mp
    ((C.c.continuous.isClosedEmbedding C.inj).isEmbedding.comp IsEmbedding.subtypeVal))

variable [T2Space E]

omit [T2Space N] [CompactSpace P] in
theorem near_missing {V : Set N} (op : IsOpen V) (sub : C.Λ ⊆ V) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧
      ∀ x ∈ W \ K, ∃ y : ↥C.Λᶜ, y.val ∈ V ∧ C.place y = x := by
  let D := (Subtype.val : ↥C.Λᶜ → N) ⁻¹' Vᶜ
  have cd : IsCompact (C.place '' D) := (compact_outside op sub).image C.embedded.continuous
  have avoid : p ∈ (C.place '' D)ᶜ := fun h => C.absent (image_subset_range _ _ h)
  obtain ⟨W,opW,hp,cov⟩ := C.covers
  refine ⟨W \ C.place '' D,opW.sdiff cd.isClosed,⟨hp,avoid⟩,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := cov ⟨hx.1.1,hx.2⟩
  refine ⟨y,?_,hy⟩
  exact by_contra fun hout => hx.1.2 ⟨y,hout,hy⟩

/-- The actual chain of inclusions through the surviving collar. -/
theorem sandwich :
    ∃ h : I, 0 < h ∧ ∃ W : Set E, IsOpen W ∧ p ∈ W ∧
      W \ K ⊆ range (C.spatial h) ∧ range (C.spatial h) ⊆ U := by
  obtain ⟨h,hh,clear⟩ := thin C.compact C.bottom
  obtain ⟨V,op,sub,pre⟩ := neighborhood C.near C.free hh
  obtain ⟨W,ow,hp,cover⟩ := C.near_missing op sub
  refine ⟨h,hh,W,ow,hp,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := cover x hx
    obtain ⟨q,hq,e⟩ := pre y.val hy
    have off : C.c q ∉ C.Λ := e.symm ▸ y.property
    exact ⟨⟨q,hq,off⟩,congrArg C.place (Subtype.ext e)⟩
  · rintro _ ⟨q,rfl⟩
    exact C.outside _ (clear q.val q.property.1)

include C in
theorem abelian (shape : SectionShape P) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ ∃ inc : W \ K ⊆ U, AbelianIn inc := by
  obtain ⟨h,hh,W,ow,hp,left,right⟩ := C.sandwich
  exact ⟨W,ow,hp,left.trans right,abelian_between (C.spatial_embedding h)
    (slab_abelian shape C.free hh) left right⟩

end Chart
end
end Quadrisecants.EndCollar
