module

public import WildKnot.CutComparisonPathHomology

@[expose] public section

/-!
# Small path chains with a pulled-back character

The inclusion into all finite paths and singular triangles is an isomorphism
in degree one, for every cover by neighborhoods.
-/

namespace WildKnot.PathBar.Total.Small
noncomputable section
open Set
open WildKnot.Singular.PathModel
open WildKnot.Singular.PathModel.Pullback

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
  (π : C(Y,X)) (R : Routes x₀) (χ : Loops x₀ →* Coeff) (F : Cover Y)

def edges : Set (Arrow Y) := {a | ∃ U, F.allowed U ∧ range a.p ⊆ U}

def faces : Set C(Δ,Y) := {f | ∃ U, F.allowed U ∧ range f ⊆ U}

abbrev E := Finsupp.supported Coeff Coeff (edges F)
abbrev T := Finsupp.supported Coeff Coeff (faces F)

theorem map_narrow {n : ℕ} {A : Type} (e : WildKnot.Singular.PathModel.S Y (n+1) ≃ A)
    (P : Set A) (h : ∀ φ, e φ ∈ P ↔ ∃ U, F.allowed U ∧ range φ ⊆ U) :
    (Pullback.narrow F n).map (Finsupp.domLCongr e).toLinearMap =
      Finsupp.supported Coeff Coeff P := by
  let L : Pullback.T Y n ≃ₗ[Coeff] (A →₀ Coeff) := Finsupp.domLCongr e
  have he (x : Pullback.T Y n) (φ : WildKnot.Singular.PathModel.S Y (n+1)) :
      e φ ∈ (L x).support ↔ φ ∈ x.support := by
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    change Finsupp.equivMapDomain e x (e φ) ≠ 0 ↔ _
    rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  ext y
  obtain ⟨x,rfl⟩ := L.surjective y
  rw [Finsupp.mem_supported]
  constructor
  · rintro ⟨w,hw,heq⟩
    have : w = x := L.injective heq
    subst w
    rintro a ha
    obtain ⟨φ,rfl⟩ := e.surjective a
    exact (h φ).mpr (hw φ ((he x φ).mp ha))
  · intro hx
    exact ⟨x,fun φ hφ => (h φ).mp (hx ((he x φ).mpr hφ)),rfl⟩

def eMap : ↥(Pullback.narrow F 1) ≃ₗ[Coeff] ↥(E F) :=
  Pullback.arrows.ofSubmodules _ _ (map_narrow F WildKnot.Singular.PathModel.edge
    (edges F) fun φ => by simp [edges,edge_range])

def tMap : ↥(Pullback.narrow F 2) ≃ₗ[Coeff] ↥(T F) :=
  Pullback.triangles.ofSubmodules _ _ (map_narrow F WildKnot.Singular.PathModel.simplex
    (faces F) fun φ => by simp [faces,simplex_range])

theorem face_small (x : C(Δ,Y) →₀ Coeff) (hx : x ∈ T F) :
    faceBd π R χ x ∈ E F := by
  obtain ⟨z,hz⟩ := (tMap F).surjective ⟨x,hx⟩
  have h : Pullback.triangles z.val = x := congrArg Subtype.val hz
  rw [← h,← Pullback.d₂_comm]
  exact (eMap F ⟨_,Pullback.d_narrow π R χ z.property⟩).property

abbrev complex : MV.Chain where
  C₀ := Y →₀ Coeff
  C₁ := ↥(E F)
  C₂ := ↥(T F)
  d₁ := (vertexBd π R χ).comp (E F).subtype
  d₂ := (faceBd π R χ).restrict (face_small π R χ F)
  sq x := by
    rw [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.restrict_apply]
    exact Total.sq π R χ x.val

def incl : MV.Map (complex π R χ F) (Total.complex π R χ) where
  f₀ := LinearMap.id
  f₁ := (E F).subtype
  f₂ := (T F).subtype
  comm₁ _ := rfl
  comm₂ _ := rfl

def changeCoordinates : MV.Map (Pullback.controlled π R χ F) (complex π R χ F) where
  f₀ := Pullback.verts.toLinearMap
  f₁ := (eMap F).toLinearMap
  f₂ := (tMap F).toLinearMap
  comm₁ x := (Pullback.d₁_comm π R χ x.val).symm
  comm₂ x := Subtype.ext (Pullback.d₂_comm π R χ x.val).symm

theorem incl_bijective : Function.Bijective (incl π R χ F).induced := by
  have hc := (changeCoordinates π R χ F).induced_bijective_of_components
    Pullback.verts.injective (eMap F).bijective (tMap F).surjective
  apply (Function.Bijective.of_comp_iff _ hc).mp
  have he : (incl π R χ F).induced ∘ (changeCoordinates π R χ F).induced =
      (Pullback.toPath π R χ).induced ∘ (Pullback.incl π R χ F).induced := by
    funext z
    obtain ⟨x,hx,rfl⟩ := (Pullback.controlled π R χ F).represent z
    simp only [Function.comp_apply,MV.Map.induced_cls]
    rfl
  rw [he]
  exact (Pullback.pathEquiv π R χ).bijective.comp (Pullback.incl_bijective π R χ F)

def equiv : (complex π R χ F).H₁ ≃ₗ[Coeff] (Total.complex π R χ).H₁ :=
  LinearEquiv.ofBijective _ (incl_bijective π R χ F)

end
end WildKnot.PathBar.Total.Small
