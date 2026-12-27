module

public import Product.BridgeUniv
public import Product.Labels

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false


/-!
# Naturality of the orbit comparison

The comparison commutes with every inclusion, in particular to both
end inclusions in the track complement.
-/

namespace WildKnot
noncomputable section
open Set Topology Chains PathBar

namespace ProductTrack.Labels
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data (WZ := WZ) η}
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

end ProductTrack.Labels
end
end WildKnot


/-!
# Comparison over a fixed source

A fixed piece may be embedded in several complements. The ambient phase
restricts to its prescribed phase, and the image can be specified by an
arbitrary set equality. The reindexing on arrows is literal composition.
-/

namespace WildKnot
noncomputable section
open Set Topology Chains PathBar

namespace ProductTrack.Labels

open WildKnot.Singular.PathModel
variable {η : ℝ} {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] {L : Data (WZ := WZ) η}
    {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ) (φ : C(Z,Energy.Target))
    (f : C(Z,X)) (hf : IsEmbedding f) (hp : p.comp f = φ)
    (U : Set X) (hu : range f = U)

include hf hp hu in
def sourceEquiv : (Energy.cells φ r).all.H₁ ≃ₗ[Coeff] (A.part r U).H₁ :=
  (Energy.embeddedGauge p r φ f hf hp U hu).equiv.trans (A.partEquiv r U).symm

include hf hp hu in
def sourceEquiv₀ :
    (Energy.cells φ r).all.complex.H₀ ≃ₗ[Coeff] (A.part r U).complex.H₀ :=
  (Energy.embeddedGauge p r φ f hf hp U hu).equiv₀.trans (A.partEquiv₀ r U).symm

theorem source_natural (z : (Energy.cells φ r).all.H₁) :
    A.equiv r ((intoPunctured (A.part r U)).induced (A.sourceEquiv r φ f hf hp U hu z)) =
      (Energy.part p r U).toAll.induced ((Energy.embeddedGauge p r φ f hf hp U hu).equiv z) := by
  rw [A.natural,sourceEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem source_natural₀ (z : (Energy.cells φ r).all.complex.H₀) :
    A.equiv₀ r ((intoPunctured (A.part r U)).induced₀ (A.sourceEquiv₀ r φ f hf hp U hu z)) =
      (Energy.part p r U).toAll.induced₀ ((Energy.embeddedGauge p r φ f hf hp U hu).equiv₀ z) := by
  rw [A.natural₀,sourceEquiv₀,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

end ProductTrack.Labels
end
end WildKnot


/-!
# Fixed subspaces of two complements

A representative over a fixed subset can be transferred verbatim to
any other ambient chart which retains its labels and its change of frame.
There is no finiteness hypothesis on the representative.
-/

namespace WildKnot
noncomputable section
open Set Topology Chains PathBar

namespace ProductTrack.Labels
open WildKnot.Singular.PathModel
variable {η : ℝ} {Z : Type} [TopologicalSpace Z] {S X Y : Set Z} {L M : Data (WZ := WZ) η}
    {p : C(↥X,Energy.Target)} {q : C(↥Y,Energy.Target)}
    (A : Labels L ↥X p) (B : Labels M ↥Y q) (r : ℕ) (φ : C(↥S,Energy.Target))
    (h : S ⊆ X) (hp : p.comp (ContinuousMap.inclusion h) = φ)
    (k : S ⊆ Y) (hq : q.comp (ContinuousMap.inclusion k) = φ)

include hp in
abbrev onSubset :
    (Energy.cells φ r).all.H₁ ≃ₗ[Coeff] (A.part r (Subtype.val ⁻¹' S)).H₁ :=
  A.sourceEquiv r φ (ContinuousMap.inclusion h) (IsEmbedding.inclusion h) hp _
    (Energy.range_incl h)

include hp in
abbrev onSubset₀ :
    (Energy.cells φ r).all.complex.H₀ ≃ₗ[Coeff] (A.part r (Subtype.val ⁻¹' S)).complex.H₀ :=
  A.sourceEquiv₀ r φ (ContinuousMap.inclusion h) (IsEmbedding.inclusion h) hp _
    (Energy.range_incl h)

theorem onSubset_natural (z : (Energy.cells (p.comp (ContinuousMap.inclusion h)) r).all.H₁) :
    A.equiv r ((intoPunctured _).induced (A.onSubset r _ h rfl z)) = Energy.incl p r h z := by
  unfold onSubset
  erw [source_natural,Energy.embeddedGauge_incl,Energy.inclGauge_equiv]
  rfl

theorem onSubset_natural₀
    (z : (Energy.cells (p.comp (ContinuousMap.inclusion h)) r).all.complex.H₀) :
    A.equiv₀ r ((intoPunctured _).induced₀ (A.onSubset₀ r _ h rfl z)) =
      Energy.incl₀ p r h z := by
  unfold onSubset₀
  erw [source_natural₀,Energy.embeddedGauge_incl,Energy.inclGauge_equiv₀]
  rfl

end ProductTrack.Labels
end
end WildKnot
