import Quadrisecants.FiniteCoverCompact

/-!
# Transporting finite containment into a cut complement

A factorization through a map with finitely generated image supplies a
containing subgroup. The same property survives passage to smaller
open sets, larger targets, and spatial embeddings.
-/

namespace Quadrisecants.EndCollar
open Set Metric Trace Topology
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Contained (f : C(X,Y)) : Prop :=
  ∀ x : X, ∃ H : Subgroup (FundamentalGroup Y (f x)), H.FG ∧
    (FundamentalGroup.map f x).range ≤ H

namespace Contained

theorem of_range {f : C(X,Y)} (fg : ∀ x, (FundamentalGroup.map f x).range.FG) :
    Contained f := fun x => ⟨_,fg x,le_rfl⟩

theorem pre {g : C(Y,Z)} (h : Contained g) (f : C(X,Y)) : Contained (g.comp f) := by
  intro x
  obtain ⟨H,hH,incl⟩ := h (f x)
  refine ⟨H,hH,?_⟩
  rintro _ ⟨u,rfl⟩
  exact incl ⟨_,(fundamental_comp f g x u).symm⟩

theorem post {f : C(X,Y)} (h : Contained f) (g : C(Y,Z)) : Contained (g.comp f) := by
  intro x
  obtain ⟨H,hH,incl⟩ := h x
  refine ⟨H.map (FundamentalGroup.map g (f x)),by infer_instance,?_⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨_,incl ⟨u,rfl⟩,(fundamental_comp f g x u).symm⟩

theorem mono {A B C D : Set X} {s : B ⊆ C}
    (h : Contained (ContinuousMap.inclusion s)) (l : A ⊆ B) (r : C ⊆ D) :
    Contained (ContinuousMap.inclusion (l.trans (s.trans r))) :=
  (h.pre (ContinuousMap.inclusion l)).post (ContinuousMap.inclusion r)

theorem small {S : Set X} (h : Contained (ContinuousMap.subtypeVal S)) :
    FiniteCover.Small S := fun x hx => h ⟨x,hx⟩

/-- Restrict a spatial chart at the source and include the target in
the test complement. -/
theorem small_in {A B : Set X} {inc : A ⊆ B}
    (h : Contained (ContinuousMap.inclusion inc)) {j : X → Y} (emb : IsEmbedding j)
    {V T : Set Y} (left : T ∩ V ⊆ j '' A) (right : j '' B ⊆ T) :
    FiniteCover.Small ((Subtype.val : T → Y) ⁻¹' V) := by
  let W := (Subtype.val : T → Y) ⁻¹' V
  choose a ha using fun x : W => show ∃ y : A, j y = x.val.val from by
    obtain ⟨y,hy,eq⟩ := left ⟨x.val.property,x.property⟩
    exact ⟨⟨y,hy⟩,eq⟩
  have ca : Continuous a := (emb.comp IsEmbedding.subtypeVal).continuous_iff.mpr
    (show Continuous ((j ∘ Subtype.val) ∘ a) by
      rw [show (j ∘ Subtype.val) ∘ a = fun x => x.val.val from funext ha]
      exact continuous_subtype_val.comp continuous_subtype_val)
  let f : C(↥W,↥A) := ⟨a,ca⟩
  let g : C(↥B,↥T) := ⟨fun y => ⟨j y,right (mem_image_of_mem j y.property)⟩,
    (emb.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have e : g.comp ((ContinuousMap.inclusion inc).comp f) = ContinuousMap.subtypeVal W :=
    ContinuousMap.ext fun x => Subtype.ext (ha x)
  have k := (h.pre f).post g
  rw [e] at k
  exact k.small

end Contained

variable {E : Type*} [MetricSpace E]

/-- The finite containment conclusion at one point. -/
def FiniteAt (K : Set E) (p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧
    ∃ inc : ball p r \ K ⊆ ball p ε \ K, Contained (ContinuousMap.inclusion inc)

/-- Finite generation at one intermediate scale implies finite
containment for an inner round ball. -/
theorem finiteAt_of_regions {K : Set E} {p : E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B U : Set E, p ∈ interior B ∧ U ⊆ ball p ε ∧
      ∃ inc : B \ K ⊆ U \ K, ∀ x, (FundamentalGroup.map (ContinuousMap.inclusion inc) x).range.FG) :
    FiniteAt K p := by
  intro ε hε
  obtain ⟨B,U,mem,sub,inc,fg⟩ := h ε hε
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp mem)
  have left : ball p (min r ε) ⊆ B := (ball_subset_ball (min_le_left _ _)).trans s
  exact ⟨min r ε,lt_min hr hε,min_le_right _ _,_,
    (Contained.of_range fg).mono (sdiff_subset_sdiff_left left) (sdiff_subset_sdiff_left sub)⟩

end
end Quadrisecants.EndCollar
