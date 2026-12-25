module

public import WildKnot.BoundedNerveCones

@[expose] public section

/-!
# Passing to smaller simplices after completion

A controlled change of edges, homotopic to the identity and fixing small
edges, gives an isomorphism on first homology if the boundary of every
triangle can be filled after this change. The conditions are all tested on
single simplices, even when the ambient chains have infinite support.
-/

namespace WildKnot.Chains.Cells.Part
noncomputable section

variable {D : Cells} (U V : D.Part)

/-- Data for removing an arbitrary family of large simplices. -/
structure Refinement where
  sub₀ : U.S₀ ⊆ V.S₀
  sub₁ : U.S₁ ⊆ V.S₁
  sub₂ : U.S₂ ⊆ V.S₂
  P : Operator D.w₁ D.w₁ 0
  K : Operator D.w₁ D.w₂ 0
  Q : Operator D.w₂ D.w₂ 0
  small₁ : ∀ i ∈ V.S₁, ∀ j, P.entry i j ≠ 0 → j ∈ U.S₁
  small₂ : ∀ i ∈ V.S₂, ∀ j, Q.entry i j ≠ 0 → j ∈ U.S₂
  stays : ∀ i ∈ V.S₁, ∀ j, K.entry i j ≠ 0 → j ∈ V.S₂
  fixes : ∀ i ∈ U.S₁, P.linear (atom D.w₁ i) = atom D.w₁ i
  move : ∀ i ∈ V.S₁, D.d₂.linear (K.linear (atom D.w₁ i)) + P.linear (atom D.w₁ i) = atom D.w₁ i
  fill : ∀ i ∈ V.S₂, D.d₂.linear (Q.linear (atom D.w₂ i)) = P.linear (D.d₂.linear (atom D.w₂ i))

namespace Refinement
variable {U V} (A : U.Refinement V)

def inclusion : MV.Map U.complex V.complex where
  f₂ := Submodule.inclusion (supported_mono D.w₂ A.sub₂)
  f₁ := Submodule.inclusion (supported_mono D.w₁ A.sub₁)
  f₀ := Submodule.inclusion (supported_mono D.w₀ A.sub₀)
  comm₂ _ := rfl
  comm₁ _ := rfl

theorem fixed (x : space D.w₁) (hx : x ∈ supported D.w₁ U.S₁) : A.P.linear x = x := by
  refine agree_on_support A.P.linear LinearMap.id (a := 0) (b := 0) ?_ ?_ A.fixes x hx
  · intro y t hy
    rw [Operator.coordinates_linear]
    exact A.P.shift _ _ hy
  · intro y t hy
    rw [add_zero]
    exact hy

theorem moved (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁) :
    D.d₂.linear (A.K.linear x) + A.P.linear x = x := by
  refine agree_on_support (D.d₂.linear.comp A.K.linear + A.P.linear) LinearMap.id
    (a := 0) (b := 0) ?_ ?_ A.move x hx
  · intro y t hy
    simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
    apply (filtration _ _).add_mem
    · simpa only [add_zero] using D.d₂.shift _ _ (A.K.shift _ _ hy)
    · exact A.P.shift _ _ hy
  · intro y t hy
    rw [add_zero]
    exact hy

theorem filled (x : space D.w₂) (hx : x ∈ supported D.w₂ V.S₂) :
    D.d₂.linear (A.Q.linear x) = A.P.linear (D.d₂.linear x) := by
  refine agree_on_support (D.d₂.linear.comp A.Q.linear) (A.P.linear.comp D.d₂.linear)
    (a := 0) (b := 0) ?_ ?_ A.fill x hx
  · intro y t hy
    simp only [LinearMap.comp_apply,Operator.coordinates_linear]
    simpa only [add_zero] using D.d₂.shift _ _ (A.Q.shift _ _ hy)
  · intro y t hy
    simp only [LinearMap.comp_apply,Operator.coordinates_linear]
    simpa only [add_zero] using A.P.shift _ _ (D.d₂.shift _ _ hy)

theorem injective : Function.Injective A.inclusion.induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := U.complex.represent z
  rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hz
  obtain ⟨y,hy⟩ := hz
  have h : D.d₂.linear y.val = x.val := congrArg Subtype.val hy
  apply (U.complex.cls_zero hx).mpr
  exact ⟨⟨A.Q.linear y.val,A.Q.maps_supported A.small₂ y.property⟩,
    Subtype.ext ((A.filled _ y.property).trans
      ((congrArg A.P.linear h).trans (A.fixed _ x.property)))⟩

theorem surjective : Function.Surjective A.inclusion.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := V.complex.represent z
  have hx' : D.d₁.linear x.val = 0 := congrArg Subtype.val hx
  have h := A.moved x.val x.property
  let y : U.complex.C₁ := ⟨A.P.linear x.val,A.P.maps_supported A.small₁ x.property⟩
  have hy : U.complex.d₁ y = 0 := by
    apply Subtype.ext
    have he := congrArg D.d₁.linear h
    rw [map_add,D.square,zero_add,hx'] at he
    exact he
  refine ⟨U.complex.cls y hy,?_⟩
  rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
  exact ⟨⟨A.K.linear x.val,A.K.maps_supported A.stays x.property⟩,
    Subtype.ext (eq_sub_of_add_eq h)⟩

def equiv : U.H₁ ≃ₗ[Coeff] V.H₁ :=
  LinearEquiv.ofBijective _ ⟨A.injective,A.surjective⟩

end Refinement
end
end WildKnot.Chains.Cells.Part
