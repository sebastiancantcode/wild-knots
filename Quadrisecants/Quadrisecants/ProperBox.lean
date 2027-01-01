import Mathlib.Topology.Maps.Proper.Basic

namespace Quadrisecants.Family

open Set Topology

variable {X Y : Type*}

/-- Restrict the source to the part of the box lying over the target. -/
def restricted (f : X → Y) (Q : Set X) (O : Set Y) (x : ↥(Q ∩ f ⁻¹' O)) : O :=
  ⟨f x,x.property.2⟩

variable [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {Q : Set X} {O : Set Y}

/-- The restriction factors through its closed graph in the product of
the compact box with the target. The target can be any subset. -/
theorem proper_on_preimage [T2Space Y] (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    IsProperMap (restricted f Q O) := by
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let e : ↥(Q ∩ f ⁻¹' O) → Q × O := fun x => (⟨x,x.property.1⟩,restricted f Q O x)
  have cf : Continuous (fun x : Q => f x) :=
    hf.comp_continuous continuous_subtype_val (fun x => x.property)
  have cl : Continuous (fun x : ↥(Q ∩ f ⁻¹' O) => (⟨x,x.property.1⟩ : Q)) :=
    continuous_subtype_val.subtype_mk _
  have ce : Continuous e := cl.prodMk ((cf.comp cl).subtype_mk _)
  have emb : IsEmbedding e := IsEmbedding.of_comp ce
    (show Continuous (fun p : Q × O => (p.1 : X)) from continuous_subtype_val.comp continuous_fst)
    IsEmbedding.subtypeVal
  have eq : range e = {p : Q × O | f p.1 = p.2.val} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      change f p.1 = p.2.val at h
      exact ⟨⟨p.1,p.1.property,show f p.1 ∈ O from h.symm ▸ p.2.property⟩,
        Prod.ext rfl (Subtype.ext h)⟩
  have closed : IsClosedEmbedding e := by
    refine ⟨emb,?_⟩
    rw [eq]
    exact isClosed_eq (cf.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  exact isProperMap_snd_of_compactSpace.comp closed.isProperMap

/-- Missing the boundary makes the domain open in the ambient space. -/
theorem isOpen_on_preimage (hf : ContinuousOn f Q) (hO : IsOpen O)
    (hbd : ∀ x ∈ frontier Q, f x ∉ O) : IsOpen (Q ∩ f ⁻¹' O) := by
  have eq : Q ∩ f ⁻¹' O = interior Q ∩ f ⁻¹' O := by
    refine Subset.antisymm (fun x hx => ⟨?_,hx.2⟩) (fun _ hx => ⟨interior_subset hx.1,hx.2⟩)
    by_contra h
    exact hbd x ⟨subset_closure hx.1,h⟩ hx.2
  rw [eq]
  exact (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior hO

end Quadrisecants.Family
