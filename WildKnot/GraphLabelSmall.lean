module

public import WildKnot.GraphLabels
public import WildKnot.SingularRanks

@[expose] public section

/-!
# Refinement from arbitrary singular maps to the narrow labels

For every subset of the original space, relative neighborhoods are
obtained by intersecting a small neighborhood with this subset.
Consequently the same adaptive subdivision applies to the graph, the
neighborhood and every piece of the surface with no openness restriction.
-/

namespace WildKnot.Cut.GraphBridge.Labels
open Set Topology Energy PathBar Chains
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data η} {X : Type} [TopologicalSpace X]
  {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ) (U : Set X)

def narrow : (cells p r).Part where
  S₀ := U
  S₁ := {e : Arrow X | range e.p ⊆ U ∧ A.small (range e.p)}
  S₂ := {f : C(Δ,X) | range f ⊆ U ∧ A.small (range f)}
  face₂ f hf e h := ⟨(faces p r f e h).1.trans hf.1,A.mono (faces p r f e h).1 hf.2⟩
  face₁ e he x h := he.1 (endpoints p r e x h).1

def family : Adaptive.Family X where
  U := U
  J := {V : Set X // V ⊆ U ∧ A.small V}
  V := Subtype.val
  sub i := i.property.1
  cover x _ := by
    obtain ⟨V,hv,hs⟩ := A.near x
    exact ⟨⟨U ∩ V,inter_subset_left,A.mono inter_subset_right hs⟩,
      inter_mem_nhdsWithin _ hv⟩

theorem small_family (V : Set X) : V ⊆ U ∧ A.small V ↔ (A.family U).Small V := by
  constructor
  · exact fun h => ⟨⟨V,h⟩,Subset.rfl⟩
  · rintro ⟨i,h⟩
    exact ⟨h.trans i.property.1,A.mono h i.property.2⟩

def refinement : (A.narrow r U).Refinement (Energy.part p r U) :=
  (A.family U).refinement p r _ _ (fun _ h => h)
    (fun _ => A.small_family _ _) (fun _ => A.small_family _ _)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

def narrowEquiv : (A.narrow r U).H₁ ≃ₗ[Coeff] (Energy.part p r U).H₁ :=
  (A.refinement r U).equiv

def narrowEquiv₀ :
    (A.narrow r U).complex.H₀ ≃ₗ[Coeff] (Energy.part p r U).complex.H₀ :=
  (A.refinement r U).equiv₀ (fun _ h => h)

/-- Finite cycles admit finite narrow representatives of the same class. -/
theorem finite_narrow (z : (Energy.part p r U).complex.C₁)
    (hz : (Energy.part p r U).complex.d₁ z = 0)
    (hf : z.val ∈ finSupp (cells p r).w₁) :
    ∃ (y : (A.narrow r U).complex.C₁) (hy : (A.narrow r U).complex.d₁ y = 0),
      y.val ∈ finSupp (cells p r).w₁ ∧
      A.narrowEquiv r U ((A.narrow r U).complex.cls y hy) =
        (Energy.part p r U).complex.cls z hz := by
  let B := A.refinement r U
  let y : (A.narrow r U).complex.C₁ :=
    ⟨B.P.linear z.val,B.P.maps_supported B.small₁ z.property⟩
  have h := B.moved z.val z.property
  have hy : (A.narrow r U).complex.d₁ y = 0 := by
    have hz' : (cells p r).d₁.linear z.val = 0 := congrArg Subtype.val hz
    have he := congrArg (cells p r).d₁.linear h
    rw [map_add,Cells.square,zero_add,hz'] at he
    exact Subtype.ext he
  refine ⟨y,hy,B.P.maps_finSupp hf,?_⟩
  change B.inclusion.induced _ = _
  rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
  exact ⟨⟨B.K.linear z.val,B.K.maps_supported B.stays z.property⟩,
    Subtype.ext (eq_sub_of_add_eq h)⟩

end
end WildKnot.Cut.GraphBridge.Labels
