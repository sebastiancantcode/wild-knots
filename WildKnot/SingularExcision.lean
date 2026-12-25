module

public import WildKnot.SingularAdaptiveCompletion
public import WildKnot.SingularGoodOrdinary
public import WildKnot.CutComparisonRefinement

@[expose] public section

/-!
# Excision and finite comparison in degree one

For an open cover by two sets, inclusion of the sum of the two completed
complexes induces an isomorphism on first homology. On a space admitting
a finite angular good cover the inclusion of finite chains does likewise.
Both maps are induced by the actual inclusions.
-/

namespace WildKnot.Energy
noncomputable section
open Set PathBar Chains Topology

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ) {U V : Set X}

def pairFamily (hu : IsOpen U) (hv : IsOpen V) : Adaptive.Family X where
  U := U ∪ V
  J := Bool
  V b := if b then U else V
  sub b := by cases b; exact subset_union_right; exact subset_union_left
  cover x hx := by
    rcases hx with h | h
    · exact ⟨true,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds h)⟩
    · exact ⟨false,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds h)⟩

theorem pair_small (hu : IsOpen U) (hv : IsOpen V) (S : Set X) :
    (S ⊆ U ∨ S ⊆ V) ↔ (pairFamily hu hv).Small S := by
  constructor
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inr h
    · exact Or.inl h

def pairRefinement (hu : IsOpen U) (hv : IsOpen V) :
    ((part p r U).union (part p r V)).Refinement (part p r (U ∪ V)) :=
  (pairFamily hu hv).refinement p r _ _ (fun _ h => h)
    (fun _ => pair_small hu hv _) (fun _ => pair_small hu hv _)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

def excision (hu : IsOpen U) (hv : IsOpen V) :
    ((part p r U).union (part p r V)).H₁ ≃ₗ[Coeff] (part p r (U ∪ V)).H₁ :=
  (pairRefinement p r hu hv).equiv

namespace GoodCover
variable {p} (A : GoodCover p)

def family : Adaptive.Family X where
  U := univ
  J := A.J
  V := A.U
  sub _ := subset_univ _
  cover x _ := by
    obtain ⟨i,hi⟩ := A.cover x
    exact ⟨i,mem_nhdsWithin_of_mem_nhds ((A.isOpen i).mem_nhds hi)⟩

def refinement : (A.narrow r).Refinement (cells p r).all :=
  A.family.refinement p r _ _ (fun _ _ => trivial)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => ⟨fun _ => subset_univ _,fun _ => trivial⟩)
    (fun _ => ⟨fun _ => subset_univ _,fun _ => trivial⟩)

include A in
theorem inclusion_bijective : Function.Bijective (cells p r).all.includeFinite.induced :=
  (A.refinement r).inclusion_bijective (A.coneCover r).inclusion_bijective

include A in
theorem inclusion_injective : Function.Injective (cells p r).all.includeFinite.induced :=
  (A.inclusion_bijective r).1

def fullCompletionEquiv (A : GoodCover p) (r : ℕ) :
    (cells p r).all.finiteComplex.H₁ ≃ₗ[Coeff] (cells p r).all.H₁ :=
  LinearEquiv.ofBijective _ (A.inclusion_bijective r)

def totalEquiv (A : GoodCover p) (r : ℕ) :
    (cells p r).all.H₁ ≃ₗ[Coeff] (Total.complex p angleRoutes (character r)).H₁ :=
  (A.fullCompletionEquiv r).symm.trans (finiteEquiv p r).symm

theorem totalEquiv_symm_apply (x : (Total.complex p angleRoutes (character r)).H₁) :
    (A.totalEquiv r).symm x = (cells p r).all.includeFinite.induced (finiteEquiv p r x) := rfl

end GoodCover
end
end WildKnot.Energy
