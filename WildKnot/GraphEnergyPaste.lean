module

public import WildKnot.GraphEnergyIncl
public import WildKnot.GraphMayerParts
public import WildKnot.SingularAdaptiveCompletion

@[expose] public section

/-!
# Pasting isomorphisms of completed homology across an overlap

We allow arbitrary subspaces whose interiors cover the ambient space.
Controlled subdivision reduces this to a union of two chain subcomplexes.
The two vertical maps out of the common subspace are the unsigned
inclusions in degrees zero and one.
-/

namespace WildKnot.Energy
open Set Topology Chains
noncomputable section

variable {Y : Type} [TopologicalSpace Y] {X W I : Set Y}
    (p : C(↥X,Target)) (r : ℕ)

def ambientPairFamily (cov : X ⊆ interior W ∪ interior I) : Adaptive.Family ↥X where
  U := univ
  J := Bool
  V b := Subtype.val ⁻¹' if b then W else I
  sub _ := subset_univ _
  cover x _ := by
    rcases cov x.property with h|h
    · exact ⟨true,mem_nhdsWithin_of_mem_nhds
        (continuous_subtypeVal.continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h))⟩
    · exact ⟨false,mem_nhdsWithin_of_mem_nhds
        (continuous_subtypeVal.continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h))⟩

theorem ambientPair_small (cov : X ⊆ interior W ∪ interior I) (S : Set ↥X) :
    (S ⊆ Subtype.val ⁻¹' W ∨ S ⊆ Subtype.val ⁻¹' I) ↔ (ambientPairFamily cov).Small S := by
  constructor
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inr h
    · exact Or.inl h

def ambientPairRefinement (cov : X ⊆ interior W ∪ interior I) :
    ((part p r (Subtype.val ⁻¹' W)).union (part p r (Subtype.val ⁻¹' I))).Refinement
      (cells p r).all :=
  (ambientPairFamily cov).refinement p r _ _ (fun _ _ => trivial)
    (fun _ => ambientPair_small cov _) (fun _ => ambientPair_small cov _)
    (fun _ => ⟨fun _ => subset_univ _,fun _ => trivial⟩)
    (fun _ => ⟨fun _ => subset_univ _,fun _ => trivial⟩)

def interGauge (hw : W ⊆ X) (_hi : I ⊆ X) :
    (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.Gauge
    ((part p r (Subtype.val ⁻¹' W)).inter (part p r (Subtype.val ⁻¹' I))) :=
  subspaceGauge p r (inter_subset_left.trans hw) _ (by rw [Energy.inter,range_incl,preimage_inter])

theorem pasteFinite (hw : W ⊆ X) (hi : I ⊆ X) (cov : X ⊆ interior W ∪ interior I)
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion hw)) r).all.H₁]
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion hi)) r).all.H₁]
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀] :
    Module.Finite Coeff (cells p r).all.H₁ := by
  let V := part p r (Subtype.val ⁻¹' W)
  let U := part p r (Subtype.val ⁻¹' I)
  let : Module.Finite Coeff V.H₁ := Module.Finite.equiv (inclusionEquiv r p hw)
  let : Module.Finite Coeff U.H₁ := Module.Finite.equiv (inclusionEquiv r p hi)
  let : Module.Finite Coeff (V.inter U).complex.H₀ :=
    Module.Finite.equiv (interGauge p r hw hi).equiv₀
  let : Module.Finite Coeff (V.union U).H₁ := V.unionFinite U
  exact Module.Finite.equiv (ambientPairRefinement p r cov).equiv

theorem interGauge_left (hw : W ⊆ X) (hi : I ⊆ X)
    (z : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.H₁) :
    inclusionEquiv r p hw (incl (p.comp (ContinuousMap.inclusion hw)) r
      inter_subset_left z) =
      ((part p r (Subtype.val ⁻¹' W)).interLeft (part p r (Subtype.val ⁻¹' I))).induced
        ((interGauge p r hw hi).equiv z) :=
  incl_natural p r hw inter_subset_left
    ((part p r (Subtype.val ⁻¹' W)).inter (part p r (Subtype.val ⁻¹' I)))
    (by rw [Energy.inter,range_incl,preimage_inter]) inter_subset_left inter_subset_left
    inter_subset_left z

theorem interGauge_right (hw : W ⊆ X) (hi : I ⊆ X)
    (z : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.H₁) :
    inclusionEquiv r p hi (incl (p.comp (ContinuousMap.inclusion hi)) r
      inter_subset_right z) =
      ((part p r (Subtype.val ⁻¹' W)).interRight (part p r (Subtype.val ⁻¹' I))).induced
        ((interGauge p r hw hi).equiv z) :=
  incl_natural p r hi inter_subset_right
    ((part p r (Subtype.val ⁻¹' W)).inter (part p r (Subtype.val ⁻¹' I)))
    (by rw [Energy.inter,range_incl,preimage_inter]) inter_subset_right inter_subset_right
    inter_subset_right z

theorem interGauge_left₀ (hw : W ⊆ X) (hi : I ⊆ X)
    (z : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀) :
    inclusionEquiv₀ r p hw (incl₀ (p.comp (ContinuousMap.inclusion hw)) r
      inter_subset_left z) =
      ((part p r (Subtype.val ⁻¹' W)).interLeft (part p r (Subtype.val ⁻¹' I))).induced₀
        ((interGauge p r hw hi).equiv₀ z) :=
  incl_natural₀ p r hw inter_subset_left
    ((part p r (Subtype.val ⁻¹' W)).inter (part p r (Subtype.val ⁻¹' I)))
    (by rw [Energy.inter,range_incl,preimage_inter]) inter_subset_left inter_subset_left
    inter_subset_left z

theorem interGauge_right₀ (hw : W ⊆ X) (hi : I ⊆ X)
    (z : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀) :
    inclusionEquiv₀ r p hi (incl₀ (p.comp (ContinuousMap.inclusion hi)) r
      inter_subset_right z) =
      ((part p r (Subtype.val ⁻¹' W)).interRight (part p r (Subtype.val ⁻¹' I))).induced₀
        ((interGauge p r hw hi).equiv₀ z) :=
  incl_natural₀ p r hi inter_subset_right
    ((part p r (Subtype.val ⁻¹' W)).inter (part p r (Subtype.val ⁻¹' I)))
    (by rw [Energy.inter,range_incl,preimage_inter]) inter_subset_right inter_subset_right
    inter_subset_right z

theorem transport_square
    {A B C D E F G H : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
    [Module Coeff A] [Module Coeff B] [Module Coeff C] [Module Coeff D]
    [Module Coeff E] [Module Coeff F] [Module Coeff G] [Module Coeff H]
    {a : A →ₗ[Coeff] B} {b : C →ₗ[Coeff] D} {c : E →ₗ[Coeff] F} {d : G →ₗ[Coeff] H}
    {s : A ≃ₗ[Coeff] C} {t : B ≃ₗ[Coeff] D}
    {u : A ≃ₗ[Coeff] E} {v : B ≃ₗ[Coeff] F}
    {s' : E ≃ₗ[Coeff] G} {t' : F ≃ₗ[Coeff] H}
    (l : ∀ x, t (a x) = b (s x)) (m : ∀ x, v (a x) = c (u x))
    (k : ∀ y, t' (c y) = d (s' y)) (z : C) :
    (t.symm.trans (v.trans t')) (b z) = d ((s.symm.trans (u.trans s')) z) := by
  obtain ⟨x,rfl⟩ := s.surjective z
  rw [← l,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,m,k,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]

variable {Y' : Type} [TopologicalSpace Y'] {X' W' I' : Set Y'}

def pasteEquiv (p : C(↥X,Target)) (p' : C(↥X',Target)) (r : ℕ)
    (hw : W ⊆ X) (hi : I ⊆ X) (cov : X ⊆ interior W ∪ interior I)
    (hw' : W' ⊆ X') (hi' : I' ⊆ X') (cov' : X' ⊆ interior W' ∪ interior I')
    (w₁ : (cells (p.comp (ContinuousMap.inclusion hw)) r).all.H₁ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion hw')) r).all.H₁)
    (i₁ : (cells (p.comp (ContinuousMap.inclusion hi)) r).all.H₁ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion hi')) r).all.H₁)
    (s₁ : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.H₁ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion
      (show W' ∩ I' ⊆ X' from inter_subset_left.trans hw'))) r).all.H₁)
    (w₀ : (cells (p.comp (ContinuousMap.inclusion hw)) r).all.complex.H₀ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion hw')) r).all.complex.H₀)
    (i₀ : (cells (p.comp (ContinuousMap.inclusion hi)) r).all.complex.H₀ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion hi')) r).all.complex.H₀)
    (s₀ : (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀ ≃ₗ[Coeff]
      (cells (p'.comp (ContinuousMap.inclusion
      (show W' ∩ I' ⊆ X' from inter_subset_left.trans hw'))) r).all.complex.H₀)
    (left₁ : ∀ z, w₁ (incl (p.comp (.inclusion hw)) r inter_subset_left z) =
      incl (p'.comp (.inclusion hw')) r inter_subset_left (s₁ z))
    (right₁ : ∀ z, i₁ (incl (p.comp (.inclusion hi)) r inter_subset_right z) =
      incl (p'.comp (.inclusion hi')) r inter_subset_right (s₁ z))
    (left₀ : ∀ z, w₀ (incl₀ (p.comp (.inclusion hw)) r inter_subset_left z) =
      incl₀ (p'.comp (.inclusion hw')) r inter_subset_left (s₀ z))
    (right₀ : ∀ z, i₀ (incl₀ (p.comp (.inclusion hi)) r inter_subset_right z) =
      incl₀ (p'.comp (.inclusion hi')) r inter_subset_right (s₀ z)) :
    (cells p r).all.H₁ ≃ₗ[Coeff] (cells p' r).all.H₁ := by
  refine (ambientPairRefinement p r cov).equiv.symm.trans
    ((Cells.Part.unionEquiv _ _ _ _
      ((inclusionEquiv r p hw).symm.trans (w₁.trans (inclusionEquiv r p' hw')))
      ((inclusionEquiv r p hi).symm.trans (i₁.trans (inclusionEquiv r p' hi')))
      ((interGauge p r hw hi).equiv.symm.trans (s₁.trans (interGauge p' r hw' hi').equiv))
      ((inclusionEquiv₀ r p hw).symm.trans (w₀.trans (inclusionEquiv₀ r p' hw')))
      ((inclusionEquiv₀ r p hi).symm.trans (i₀.trans (inclusionEquiv₀ r p' hi')))
      ((interGauge p r hw hi).equiv₀.symm.trans (s₀.trans (interGauge p' r hw' hi').equiv₀))
      ?_ ?_ ?_ ?_).trans (ambientPairRefinement p' r cov').equiv)
  · exact transport_square (interGauge_left p r hw hi) left₁ (interGauge_left p' r hw' hi')
  · exact transport_square (interGauge_right p r hw hi) right₁ (interGauge_right p' r hw' hi')
  · exact transport_square (interGauge_left₀ p r hw hi) left₀ (interGauge_left₀ p' r hw' hi')
  · exact transport_square (interGauge_right₀ p r hw hi) right₀ (interGauge_right₀ p' r hw' hi')

end
end WildKnot.Energy
