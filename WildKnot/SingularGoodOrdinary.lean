module

public import WildKnot.SingularGoodComparison
public import WildKnot.CutComparisonPathInclusion

@[expose] public section

/-!
# Ordinary and completed homology for a chartwise complex

The comparison to the full finite singular complex passes first through
finite chains in the same charts. Thus the character and phase lifts on
the completed side agree with the given finite coefficient system.
-/

namespace WildKnot.Energy.GoodCover
noncomputable section
open Set PathBar PathBar.Total Chains

variable {X : Type} [TopologicalSpace X] {p : C(X,Target)} (A : GoodCover p) (r : ℕ)

def control : WildKnot.Singular.PathModel.Cover X :=
  WildKnot.Singular.Control.ofCover A.U A.isOpen
    (fun x _ => mem_iUnion.mpr (A.cover x))

theorem edges_eq : Small.edges A.control = (A.narrow r).S₁ := by
  ext a
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩

theorem faces_eq : Small.faces A.control = (A.narrow r).S₂ := by
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩

def adjust {ι : Type} (w : ι → ℝ) {S T : Set ι} (h : S = T) :
    Finsupp.supported Coeff Coeff S ≃ₗ[Coeff] finiteChains w T :=
  (LinearEquiv.ofEq _ _ (congrArg (Finsupp.supported Coeff Coeff) h)).trans (packOn w T)

private theorem adjust_val {ι : Type} (w : ι → ℝ) {S T : Set ι} (h : S = T)
    (x : Finsupp.supported Coeff Coeff S) : (adjust w h x).val = pack w x.val := by
  subst T
  rfl

def finiteMap :
    MV.Map (Small.complex p angleRoutes (character r) A.control)
      (A.narrow r).finiteComplex where
  f₀ := (packAll (wt₀ p r)).toLinearMap
  f₁ := (adjust (wt₁ p r) (A.edges_eq r)).toLinearMap
  f₂ := (adjust (wt₂ p r) (A.faces_eq r)).toLinearMap
  comm₁ x := by
    apply Subtype.ext
    change onArrows p r (adjust (wt₁ p r) (A.edges_eq r) x).val =
      pack (wt₀ p r) (vertexBd p angleRoutes (character r) x.val)
    erw [adjust_val]
    exact extendOperator_pack _ _ _ (fun a x h => (endpoints p r a x h).2) x.val
  comm₂ x := by
    apply Subtype.ext
    change onFaces p r (adjust (wt₂ p r) (A.faces_eq r) x).val =
      (adjust (wt₁ p r) (A.edges_eq r)
        ((Small.complex p angleRoutes (character r) A.control).d₂ x)).val
    erw [adjust_val,adjust_val]
    exact extendOperator_pack _ _ _ (fun f e h => (faces p r f e h).2) x.val

def finiteSmallEquiv :
    (Small.complex p angleRoutes (character r) A.control).H₁ ≃ₗ[Coeff]
      (A.narrow r).finiteComplex.H₁ :=
  LinearEquiv.ofBijective _ ((A.finiteMap r).induced_bijective_of_components
    (packAll (wt₀ p r)).injective (adjust _ (A.edges_eq r)).bijective
    (adjust _ (A.faces_eq r)).surjective)

def ordinaryEquiv :
    (A.narrow r).finiteComplex.H₁ ≃ₗ[Coeff] (Total.complex p angleRoutes (character r)).H₁ :=
  (A.finiteSmallEquiv r).symm.trans (Small.equiv p angleRoutes (character r) A.control)

def singularEquiv :
    (A.narrow r).H₁ ≃ₗ[Coeff] (Total.complex p angleRoutes (character r)).H₁ :=
  (A.completionEquiv r).symm.trans (A.ordinaryEquiv r)

end
end WildKnot.Energy.GoodCover
