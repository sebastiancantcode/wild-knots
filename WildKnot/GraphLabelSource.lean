module

public import WildKnot.GraphLabelNatural

@[expose] public section

/-!
# Comparison over a fixed source

A fixed piece may be embedded in several complements. The ambient phase
restricts to its prescribed phase, and the image can be specified by an
arbitrary set equality. The reindexing on arrows is literal composition.
-/

namespace WildKnot
noncomputable section
open Topology Set Chains PathBar

namespace Energy

variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
    (p : C(X,Target)) (r : ℕ) (φ : C(Z,Target))
    (f : C(Z,X)) (hf : IsEmbedding f) (hp : p.comp f = φ)
    (U : Set X) (hu : range f = U)

include hf hp hu in
def embeddedGauge : (cells φ r).all.Gauge (part p r U) := by
  subst φ U
  exact Restriction.gauge f p r hf

theorem embedded_index (i : (cells φ r).all.S₁) :
    ((embeddedGauge p r φ f hf hp U hu).g₁.index i).val = Restriction.push f i.val := by
  subst φ U
  rfl

theorem embedded_factor (i : (cells φ r).all.S₁) :
    (embeddedGauge p r φ f hf hp U hu).g₁.factor i = 1 := by
  subst φ U
  rfl

theorem embedded_at (z : (cells φ r).all.complex.C₁) (e : Arrow Z) :
    ((embeddedGauge p r φ f hf hp U hu).map.f₁ z).val.val (Restriction.push f e) =
      z.val.val e := by
  let g := embeddedGauge p r φ f hf hp U hu
  have h := g.g₁.act_at z ⟨e,trivial⟩
  unfold g at h
  rw [embedded_index,embedded_factor,one_mul] at h
  exact h

end Energy

namespace Cut.GraphBridge.Labels

open WildKnot.Singular.PathModel
variable {η : ℝ} {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] {L : Data η}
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

def uses (e : Arrow Z) : Prop :=
  ∃ i : (A.part r U).S₁, Energy.Restriction.push f e = edge (A.base i.val)

def agrees (x : (A.part r U).complex.C₁) (y : (Energy.cells φ r).all.complex.C₁) : Prop :=
  ∀ (i : (A.part r U).S₁) (e : Arrow Z), Energy.Restriction.push f e = edge (A.base i.val) →
    y.val.val e = A.factor r i.val * x.val.val i.val

def admissible (y : (Energy.cells φ r).all.complex.C₁) : Prop :=
  ∀ e : Arrow Z, y.val.val e ≠ 0 → A.uses r f U e

theorem edge_inside (e : Arrow Z) :
    A.uses r f U e ↔ Energy.Restriction.push f e ∈ (A.narrow r U).S₁ := by
  constructor
  · rintro ⟨i,h⟩
    rw [h]
    exact ((A.gauge r U).g₁.index i).property
  · intro h
    obtain ⟨i,hi⟩ := (A.gauge r U).g₁.index.surjective ⟨_,h⟩
    exact ⟨i,congrArg Subtype.val hi.symm⟩

theorem realization {x : (A.part r U).complex.C₁} (hx : (A.part r U).complex.d₁ x = 0)
    {y : (Energy.cells φ r).all.complex.C₁}
    (hy : (Energy.cells φ r).all.complex.d₁ y = 0)
    (h : (Energy.embeddedGauge p r φ f hf hp U hu).map.f₁ y =
      (A.refinement r U).inclusion.f₁ ((A.gauge r U).map.f₁ x)) :
    A.sourceEquiv r φ f hf hp U hu ((Energy.cells φ r).all.complex.cls y hy) =
      (A.part r U).complex.cls x hx ∧ A.agrees r φ f U x y := by
  constructor
  · apply (A.partEquiv r U).injective
    rw [sourceEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    change (Energy.embeddedGauge p r φ f hf hp U hu).map.induced ((Energy.cells φ r).all.complex.cls y hy) =
      (A.refinement r U).inclusion.induced ((A.gauge r U).map.induced ((A.part r U).complex.cls x hx))
    rw [MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls]
    exact congrArg (Submodule.Quotient.mk (p:=(Energy.part p r U).complex.boundaries))
      (Subtype.ext h)
  · intro i e he
    rw [← Energy.embedded_at p r φ f hf hp U hu y e,h,he]
    exact (A.gauge r U).g₁.act_at x i


/-- Each representative on the orbit side determines a representative over
the original fixed piece with exactly the corresponding support. -/
theorem descend {x : (A.part r U).complex.C₁} (hx : (A.part r U).complex.d₁ x = 0) :
    ∃ (y : (Energy.cells φ r).all.complex.C₁) (hy : (Energy.cells φ r).all.complex.d₁ y = 0),
      A.sourceEquiv r φ f hf hp U hu ((Energy.cells φ r).all.complex.cls y hy) =
        (A.part r U).complex.cls x hx ∧
      A.agrees r φ f U x y ∧ A.admissible r φ f U y := by
  let g := Energy.embeddedGauge p r φ f hf hp U hu
  let a := A.gauge r U
  let b := (A.refinement r U).inclusion
  obtain ⟨y,hy⟩ := g.g₁.equiv.surjective (b.f₁ (a.map.f₁ x))
  change g.map.f₁ y = b.f₁ (a.map.f₁ x) at hy
  have hcy : (Energy.cells φ r).all.complex.d₁ y = 0 := by
    have hi : Function.Injective g.map.f₀ := g.g₀.equiv.injective
    apply hi
    erw [map_zero,← g.map.comm₁,hy]
    exact b.cycle (a.map.cycle hx)
  obtain ⟨he,ha⟩ := A.realization r φ f hf hp U hu hx hcy hy
  refine ⟨y,hcy,he,ha,?_⟩
  intro e h
  rw [A.edge_inside]
  by_contra hn
  apply h
  rw [← Energy.embedded_at p r φ f hf hp U hu y e,hy]
  exact (a.map.f₁ x).property _ hn

/-- A fixed cycle using only available arrows lifts without a further
subdivision, so each individual coefficient can be tracked. -/
theorem ascend {y : (Energy.cells φ r).all.complex.C₁}
    (hy : (Energy.cells φ r).all.complex.d₁ y = 0) (ha : A.admissible r φ f U y) :
    ∃ (x : (A.part r U).complex.C₁) (hx : (A.part r U).complex.d₁ x = 0),
      A.sourceEquiv r φ f hf hp U hu ((Energy.cells φ r).all.complex.cls y hy) =
        (A.part r U).complex.cls x hx ∧ A.agrees r φ f U x y := by
  let g := Energy.embeddedGauge p r φ f hf hp U hu
  let a := A.gauge r U
  have hs : (g.map.f₁ y).val ∈ supported (Energy.cells p r).w₁ (A.narrow r U).S₁ := by
    intro b hb
    by_cases h : b ∈ (Energy.part p r U).S₁
    · have hm : b ∈ range (Energy.Restriction.push f) := by
        rw [Energy.Restriction.push_range f hf,hu]
        exact h
      obtain ⟨e,rfl⟩ := hm
      unfold g
      rw [Energy.embedded_at]
      exact by_contra fun hne => hb ((A.edge_inside r f U e).mp (ha e hne))
    · exact (g.map.f₁ y).property b h
  obtain ⟨x,hx⟩ := a.g₁.equiv.surjective ⟨_,hs⟩
  have he : g.map.f₁ y = (A.refinement r U).inclusion.f₁ (a.map.f₁ x) :=
    Subtype.ext (congrArg (fun b : (A.narrow r U).complex.C₁ => b.val) hx.symm)
  have hcx : (A.part r U).complex.d₁ x = 0 := by
    have hi : Function.Injective a.map.f₀ := a.g₀.equiv.injective
    apply hi
    erw [map_zero,← a.map.comm₁]
    have hc := g.map.cycle hy
    rw [he] at hc
    exact Subtype.ext (congrArg (fun b : (Energy.part p r U).complex.C₀ => b.val) hc)
  exact ⟨x,hcx,A.realization r φ f hf hp U hu hcx hy he⟩

end Cut.GraphBridge.Labels
end
end WildKnot
