module

public import WildKnot.SingularRefinement
public import WildKnot.SingularFinite

@[expose] public section

/-!
# Transport of the finite comparison through a refinement

If the finite-completed comparison is an isomorphism on the smaller
complex, finite-column refinement gives the same result on the larger
one. In the injective direction the finite chain homotopy recovers a
finite filling of the original cycle from a finite filling of its image.
-/

namespace WildKnot.Chains.Cells.Part.Refinement
noncomputable section
variable {D : Cells} {U V : D.Part} (B : U.Refinement V)

include B

theorem inclusion_injective (h : Function.Injective U.includeFinite.induced) :
    Function.Injective V.includeFinite.induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := V.finiteComplex.represent z
  rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hz
  obtain ⟨y,hy⟩ := hz
  have hy' : D.d₂.linear y.val = x.val := congrArg Subtype.val hy
  let a : U.finiteComplex.C₁ :=
    ⟨B.P.linear x.val,B.P.maps_finSupp x.property.1,B.P.maps_supported B.small₁ x.property.2⟩
  let b : U.complex.C₂ := ⟨B.Q.linear y.val,B.Q.maps_supported B.small₂ y.property⟩
  have hb : D.d₂.linear b.val = a.val :=
    (B.filled _ y.property).trans (congrArg B.P.linear hy')
  have ha : U.finiteComplex.d₁ a = 0 := Subtype.ext (by
    change D.d₁.linear a.val = 0
    rw [← hb,D.square])
  have ht : U.finiteComplex.cls a ha = 0 := by
    apply h
    rw [map_zero,MV.Map.induced_cls,MV.Chain.cls_zero]
    exact ⟨b,Subtype.ext hb⟩
  obtain ⟨c,hc⟩ := (U.finiteComplex.cls_zero ha).mp ht
  have hc' : D.d₂.linear c.val = B.P.linear x.val := congrArg Subtype.val hc
  have hf := (finSupp _).add_mem (B.K.maps_finSupp x.property.1) c.property.1
  have hs := (supported _ _).add_mem (B.K.maps_supported B.stays x.property.2)
    (supported_mono D.w₂ B.sub₂ c.property.2)
  refine (V.finiteComplex.cls_zero hx).mpr ⟨⟨_,hf,hs⟩,Subtype.ext ?_⟩
  change D.d₂.linear (B.K.linear x.val + c.val) = x.val
  rw [map_add,hc']
  exact B.moved _ x.property.2

theorem inclusion_surjective (h : Function.Surjective U.includeFinite.induced) :
    Function.Surjective V.includeFinite.induced := by
  intro z
  obtain ⟨u,rfl⟩ := B.surjective z
  obtain ⟨v,rfl⟩ := h u
  obtain ⟨x,hx,rfl⟩ := U.finiteComplex.represent v
  let y : V.finiteComplex.C₁ :=
    ⟨x.val,x.property.1,supported_mono D.w₁ B.sub₁ x.property.2⟩
  have hx' : D.d₁.linear x.val = 0 := congrArg Subtype.val hx
  have hy : V.finiteComplex.d₁ y = 0 := Subtype.ext hx'
  refine ⟨V.finiteComplex.cls y hy,?_⟩
  simp only [MV.Map.induced_cls]
  rfl

theorem inclusion_bijective (h : Function.Bijective U.includeFinite.induced) :
    Function.Bijective V.includeFinite.induced :=
  ⟨B.inclusion_injective h.1,B.inclusion_surjective h.2⟩

end
end WildKnot.Chains.Cells.Part.Refinement
