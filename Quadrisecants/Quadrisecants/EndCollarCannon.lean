import Quadrisecants.EndCollar
import Quadrisecants.FlatIntervals

/-!
# From collared compactifications to the local criterion

The compactification and cross-section may change with the point and
the prescribed radius. All basepoints in the smaller complement are
treated simultaneously.
-/

namespace Quadrisecants.EndCollar
open Set Metric Wild Local Trace Topology
noncomputable section

universe u
variable {Y : Type*} [TopologicalSpace Y]

def HasEnd (K : Set Y) (p : Y) (U : Set Y) : Prop :=
  ∃ (N P : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace P)
    (_ : CompactSpace N) (_ : T2Space N) (_ : CompactSpace P),
    AbelianLoops P ∧ Nonempty (Chart N P K p U)

theorem HasEnd.abelian [T2Space Y] {K U : Set Y} {p : Y} (h : HasEnd.{u} K p U) :
    ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ ∃ inc : W \ K ⊆ U, AbelianIn inc := by
  obtain ⟨N,P,_,_,_,_,_,ab,⟨C⟩⟩ := h
  obtain ⟨t,ht,W,ow,hp,left,right⟩ := C.sandwich
  exact ⟨W,ow,hp,left.trans right,abelian_between (C.spatial_embedding t)
    (ab.of_equiv (push C.free ht)) left right⟩

theorem abelian_of_embedding {X : Type*} [TopologicalSpace X] {f : X → Y}
    (hf : IsEmbedding f) {S T : Set X} {s : f '' S ⊆ f '' T} (h : AbelianIn s) :
    ∃ inc : S ⊆ T, AbelianIn inc := by
  have inc : S ⊆ T := (image_subset_image_iff hf.injective).mp s
  let a := hf.homeomorphImage S
  let b := hf.homeomorphImage T
  have e : ContinuousMap.inclusion inc =
      (b.symm : C(↥(f '' T),↥T)).comp ((ContinuousMap.inclusion s).comp a) := by
    refine ContinuousMap.ext fun x => ?_
    change ContinuousMap.inclusion inc x = b.symm _
    apply b.injective
    rw [b.apply_symm_apply]
    rfl
  refine ⟨inc,?_⟩
  unfold AbelianIn
  rw [e]
  exact (AbelianImage.pre h (a : C(↥S,↥(f '' S)))).post (b.symm : C(↥(f '' T),↥T))

variable {E : Type*} [NormedAddCommGroup E] {K : Set E} {p : E}

def AtPoint (K : Set E) (p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → HasEnd.{u} K p (ball p ε \ K)

theorem local_of_collars (ends : AtPoint.{u} K p) : LocalAbelian K p := by
  intro ε hε
  obtain ⟨W,ow,hp,s,h⟩ := (ends ε hε).abelian
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ow p hp
  exact ⟨r,hr,_,h.mono (sdiff_subset_sdiff_left sub) Subset.rfl⟩

/-- This form allows the original spatial coordinates to be a chart
in a compact Hausdorff space such as the one-point compactification. -/
theorem local_of_embedded [T2Space Y] {f : E → Y} (hf : IsEmbedding f)
    (ends : ∀ ε : ℝ, 0 < ε → HasEnd.{u} (f '' K) (f p) (f '' (ball p ε \ K))) :
    LocalAbelian K p := by
  intro ε hε
  obtain ⟨W,ow,hp,s,h⟩ := (ends ε hε).abelian
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (ow.preimage hf.continuous) p hp
  have left : f '' (ball p r \ K) ⊆ W \ f '' K := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sub hx.1,fun hy => hx.2 (hf.injective.mem_set_image.mp hy)⟩
  exact ⟨r,hr,abelian_of_embedding hf (h.mono left Subset.rfl)⟩

theorem uniform_of_collars [NormedSpace ℝ E] (hk : IsCompact K)
    (ends : ∀ p ∈ K, AtPoint.{u} K p) : UniformAbelian K :=
  uniform_of_local hk fun p hp => local_of_collars (ends p hp)

theorem flat_of_collars [InnerProductSpace ℝ E] (cannon : CannonCriterion E)
    {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (ends : ∀ p ∈ f '' Icc a b, AtPoint.{u} (f '' Icc a b) p) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) :=
  cannon f a b hab hf hi (uniform_of_collars (isCompact_Icc.image_of_continuousOn hf) ends)

end
end Quadrisecants.EndCollar
