module

public import WildKnot.GraphLabelSource
public import WildKnot.GraphEnergyIncl

@[expose] public section

/-!
# Fixed subspaces of two complements

A representative over a fixed subset can be transferred verbatim to
any other ambient chart which retains its labels and its change of frame.
There is no finiteness hypothesis on the representative.
-/

namespace WildKnot
noncomputable section
open Topology Set Chains PathBar

namespace Energy
variable {Z : Type} [TopologicalSpace Z] {S X : Set Z} (p : C(↥X,Target)) (r : ℕ)

theorem embeddedGauge_incl (h : S ⊆ X) :
    embeddedGauge p r (p.comp (ContinuousMap.inclusion h)) (ContinuousMap.inclusion h)
      (IsEmbedding.inclusion h) rfl _ (range_incl h) = inclGauge p r h := by
  have aux (U : Set ↥X) (hu : range (ContinuousMap.inclusion h) = U) :
      embeddedGauge p r (p.comp (ContinuousMap.inclusion h)) (ContinuousMap.inclusion h)
        (IsEmbedding.inclusion h) rfl U hu =
      subspaceGauge p r h (part p r U) (congrArg (part p r) hu.symm) := by
    subst U
    rfl
  exact aux _ (range_incl h)

end Energy

namespace Cut.GraphBridge.Labels
open WildKnot.Singular.PathModel
variable {η : ℝ} {Z : Type} [TopologicalSpace Z] {S X Y : Set Z} {L M : Data η}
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

abbrev physical (X : Set Z) : C(↥X,Z) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem transfer
    (F : (A.part r (Subtype.val ⁻¹' S)).S₁ → (B.part r (Subtype.val ⁻¹' S)).S₁)
    (he : ∀ i, Energy.Restriction.push (physical X) (edge (A.base i.val)) =
      Energy.Restriction.push (physical Y) (edge (B.base (F i).val)))
    (hf : ∀ i, A.factor r i.val = B.factor r (F i).val)
    {z : (Energy.cells φ r).all.H₁}
    {x : (A.part r (Subtype.val ⁻¹' S)).complex.C₁}
    (hx : (A.part r (Subtype.val ⁻¹' S)).complex.d₁ x = 0)
    (hz : A.onSubset r φ h hp z = (A.part r (Subtype.val ⁻¹' S)).complex.cls x hx) :
    ∃ (y : (B.part r (Subtype.val ⁻¹' S)).complex.C₁)
      (hy : (B.part r (Subtype.val ⁻¹' S)).complex.d₁ y = 0),
      B.onSubset r φ k hq z = (B.part r (Subtype.val ⁻¹' S)).complex.cls y hy ∧
      ∀ i, x.val.val i.val = y.val.val (F i).val := by
  let f := ContinuousMap.inclusion h
  let g := ContinuousMap.inclusion k
  obtain ⟨a,ha,hza,hxa,hsa⟩ := A.descend r φ f (IsEmbedding.inclusion h) hp _
    (Energy.range_incl h) hx
  have hmatch (i : (A.part r (Subtype.val ⁻¹' S)).S₁) (e : Arrow ↥S)
      (hie : Energy.Restriction.push f e = edge (A.base i.val)) :
      Energy.Restriction.push g e = edge (B.base (F i).val) := by
    apply Energy.Restriction.push_injective (physical Y) IsEmbedding.subtypeVal
    exact (congrArg (Energy.Restriction.push (physical X)) hie).trans (he i)
  have hsb : B.admissible r φ g (Subtype.val ⁻¹' S) a := by
    intro e hne
    obtain ⟨i,hi⟩ := hsa e hne
    exact ⟨F i,hmatch i e hi⟩
  obtain ⟨y,hy,hzy,hya⟩ := B.ascend r φ g (IsEmbedding.inclusion k) hq _
    (Energy.range_incl k) ha hsb
  have hza' : z = (Energy.cells φ r).all.complex.cls a ha :=
    (A.onSubset r φ h hp).injective (hz.trans hza.symm)
  refine ⟨y,hy,hza' ▸ hzy,?_⟩
  intro i
  have hm : edge (A.base i.val) ∈ range (Energy.Restriction.push f) := by
    rw [Energy.Restriction.push_range f (IsEmbedding.inclusion h),Energy.range_incl h]
    change range (edge (A.base i.val)).p ⊆ _
    rw [edge_range]
    exact i.property
  obtain ⟨e,hie⟩ := hm
  apply mul_left_cancel₀ (show A.factor r i.val ≠ 0 from MV.multiplier_ne _ _ _)
  rw [← hxa i e hie,hya (F i) e (hmatch i e hie),hf]

end Cut.GraphBridge.Labels
end
end WildKnot
