module

public import WildKnot.GraphLabelGauge
public import WildKnot.GraphLabelUniv
public import WildKnot.GraphPartNatural
public import WildKnot.EnergyCuts

@[expose] public section

/-!
# Naturality of the orbit comparison

The comparison commutes with every inclusion. This applies equally to
the graph and the overlap in the local Mayer–Vietoris calculation.
-/

namespace WildKnot
noncomputable section
open Set Chains

namespace Chains.Cells.Part
variable {D : Cells} {V : D.Part} (h : V = D.all)

include h in
def allEquiv : V.H₁ ≃ₗ[Coeff] D.all.H₁ :=
  LinearEquiv.ofBijective V.toAll.induced (by
    subst V
    have he : D.all.toAll.induced = LinearMap.id := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,hz,rfl⟩ := D.all.complex.represent x
      rw [MV.Map.induced_cls]
      rfl
    rw [he]
    exact Function.bijective_id)

include h in
def allEquiv₀ : V.complex.H₀ ≃ₗ[Coeff] D.all.complex.H₀ :=
  LinearEquiv.ofBijective V.toAll.induced₀ (by
    subst V
    have he : D.all.toAll.induced₀ = LinearMap.id := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range D.all.complex.d₁) x
      rw [MV.Map.induced₀_mk]
      rfl
    rw [he]
    exact Function.bijective_id)

end Chains.Cells.Part

namespace Energy
variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ) {U V : Set X}

abbrev partIncl (h : U ⊆ V) : MV.Map (part p r U).complex (part p r V).complex :=
  (part p r U).incl (part p r V) (fun _ hi => hi.trans h) (fun _ hi => hi.trans h) h

end Energy

namespace Cut.GraphBridge.Labels
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data η}
    {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ)
    {U V : Set X} (h : U ⊆ V)

abbrev partIncl : MV.Map (A.part r U).complex (A.part r V).complex :=
  (A.part r U).incl (A.part r V)
    (fun _ hi => hi.trans h) (fun _ hi => hi.trans h) (fun _ hi => hi.trans h)

abbrev narrowIncl : MV.Map (A.narrow r U).complex (A.narrow r V).complex :=
  (A.narrow r U).incl (A.narrow r V)
    (fun _ hi => ⟨hi.1.trans h,hi.2⟩) (fun _ hi => ⟨hi.1.trans h,hi.2⟩) h

theorem part_natural (x : (A.part r U).H₁) :
    A.partEquiv r V ((A.partIncl r h).induced x) =
      (Energy.partIncl p r h).induced (A.partEquiv r U x) := by
  have hg : (A.gauge r V).equiv ((A.partIncl r h).induced x) =
      (A.narrowIncl r h).induced ((A.gauge r U).equiv x) :=
    (A.gauge r U).incl_natural (A.gauge r V) _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) x
  rw [partEquiv,partEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,hg]
  exact (A.refinement r U).incl_natural (A.refinement r V) _ _ _ _ _ _ _

theorem part_natural₀ (x : (A.part r U).complex.H₀) :
    A.partEquiv₀ r V ((A.partIncl r h).induced₀ x) =
      (Energy.partIncl p r h).induced₀ (A.partEquiv₀ r U x) := by
  have hg : (A.gauge r V).equiv₀ ((A.partIncl r h).induced₀ x) =
      (A.narrowIncl r h).induced₀ ((A.gauge r U).equiv₀ x) :=
    (A.gauge r U).incl_natural₀ (A.gauge r V) _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) x
  rw [partEquiv₀,partEquiv₀,LinearEquiv.trans_apply,LinearEquiv.trans_apply,hg]
  exact (A.refinement r U).incl_natural₀ (A.refinement r V) _ _ _ _ _ _
    (fun _ hi => hi) (fun _ hi => hi) _

def equiv : (punctured L r).H₁ ≃ₗ[Coeff] (Energy.cells p r).all.H₁ :=
  (univEquiv (P:=A.part r univ)
    (fun _ => subset_univ _) (fun _ => subset_univ _) (fun _ => subset_univ _)).trans
      ((A.partEquiv r univ).trans (Cells.Part.allEquiv (Energy.all p r)))

def equiv₀ : (punctured L r).H₀ ≃ₗ[Coeff] (Energy.cells p r).all.complex.H₀ :=
  (univEquiv₀ (P:=A.part r univ)
    (fun _ => subset_univ _) (fun _ => subset_univ _) (fun _ => subset_univ _)).trans
      ((A.partEquiv₀ r univ).trans (Cells.Part.allEquiv₀ (Energy.all p r)))

variable (U : Set X)

theorem natural (x : (A.part r U).H₁) :
    A.equiv r ((intoPunctured (A.part r U)).induced x) =
      (Energy.part p r U).toAll.induced (A.partEquiv r U x) := by
  rw [equiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  erw [univEquiv_intoPunctured]
  change (Energy.part p r univ).toAll.induced (A.partEquiv r univ
    ((A.partIncl r (subset_univ U)).induced x)) = _
  rw [A.part_natural]
  exact (Energy.part p r U).incl_trans _ _ _ _ _ _ _ _ _

theorem natural₀ (x : (A.part r U).complex.H₀) :
    A.equiv₀ r ((intoPunctured (A.part r U)).induced₀ x) =
      (Energy.part p r U).toAll.induced₀ (A.partEquiv₀ r U x) := by
  rw [equiv₀,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  erw [univEquiv_intoPunctured₀]
  change (Energy.part p r univ).toAll.induced₀ (A.partEquiv₀ r univ
    ((A.partIncl r (subset_univ U)).induced₀ x)) = _
  rw [A.part_natural₀]
  exact (Energy.part p r U).incl_trans₀ _ _ _ _ _ _ _ _ _

end Cut.GraphBridge.Labels
end
end WildKnot
