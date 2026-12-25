module

public import WildKnot.GraphPartNatural
public import WildKnot.AxisComparison

@[expose] public section

/-!
# Naturality of the ambient inclusion of a subspace

The singular labels of a subspace may occur in two ways, as simplices of
a space in its own right or as a part of an ambient complex. The comparison
uses the same label reindexing on every smaller subspace.
-/

namespace WildKnot
noncomputable section
open Chains Set Topology

namespace Chains.Gauge
variable {ι κ μ : Type} {w : ι → ℝ} {v : κ → ℝ} {u : μ → ℝ}
  {V : Set ι} {W W' : Set κ} {Z Z' : Set μ}

theorem act_comp_incl (g : Gauge w v V W) (f : Gauge v u W' Z') (d : Gauge w u V Z)
    (h : W ⊆ W') (k : Z ⊆ Z')
    (he : ∀ i : V, (f.index ⟨(g.index i).val,h (g.index i).property⟩).val = (d.index i).val)
    (hf : ∀ i : V, f.factor ⟨(g.index i).val,h (g.index i).property⟩ * g.factor i = d.factor i)
    (x : supported w V) :
    f.act (Submodule.inclusion (supported_mono v h) (g.act x)) =
      Submodule.inclusion (supported_mono u k) (d.act x) := by
  apply ext_on
  intro j
  obtain ⟨i,rfl⟩ := f.index.surjective j
  rw [f.act_at]
  change f.factor i * (g.act x).val.val i.val = (d.act x).val.val (f.index i).val
  by_cases hi : i.val ∈ W
  · obtain ⟨z,hz⟩ := g.index.surjective ⟨i.val,hi⟩
    have eq : (⟨(g.index z).val,h (g.index z).property⟩ : W') = i :=
      Subtype.ext (congrArg (fun w : W => w.val) hz)
    have hidx := he z
    have hfac := hf z
    rw [eq] at hidx hfac
    have hiz : i.val = (g.index z).val := (congrArg Subtype.val hz).symm
    rw [hiz,hidx,g.act_at,d.act_at,← mul_assoc,hfac]
  · have ho : (f.index i).val ∉ Z := by
      intro hm
      obtain ⟨z,hz⟩ := d.index.surjective ⟨_,hm⟩
      have hx : f.index ⟨(g.index z).val,h (g.index z).property⟩ = f.index i :=
        Subtype.ext ((he z).trans (congrArg Subtype.val hz))
      have heq : (g.index z).val = i.val := congrArg Subtype.val (f.index.injective hx)
      exact hi (heq ▸ (g.index z).property)
    rw [(g.act x).property _ hi,mul_zero,(d.act x).property _ ho]

end Chains.Gauge

namespace Energy

variable {Y : Type} [TopologicalSpace Y] {X S T : Set Y}
    (p : C(↥X, Target)) (r : ℕ)

theorem range_incl (h : S ⊆ X) :
    range (ContinuousMap.inclusion h) = (Subtype.val : ↥X → Y) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩

/-- Identification of the singular labels, targeting the stated part. -/
def subspaceGauge (h : S ⊆ X) (V : (cells p r).Part)
    (eq : V = part p r (range (ContinuousMap.inclusion h))) :
    (cells (p.comp (ContinuousMap.inclusion h)) r).all.Gauge V :=
  Eq.mpr (congrArg (fun W => (cells (p.comp (ContinuousMap.inclusion h)) r).all.Gauge W) eq)
    (Restriction.gauge _ _ _ (IsEmbedding.inclusion h))

theorem subspace_g₁ (h : S ⊆ X) (V : (cells p r).Part)
    (eq : V = part p r (range (ContinuousMap.inclusion h)))
    (i : (cells (p.comp (ContinuousMap.inclusion h)) r).all.S₁) :
    ((subspaceGauge p r h V eq).g₁.index i).val =
      Restriction.push (ContinuousMap.inclusion h) i.val ∧
    (subspaceGauge p r h V eq).g₁.factor i = 1 := by
  subst V
  exact ⟨rfl,rfl⟩

theorem subspace_g₀ (h : S ⊆ X) (V : (cells p r).Part)
    (eq : V = part p r (range (ContinuousMap.inclusion h)))
    (i : (cells (p.comp (ContinuousMap.inclusion h)) r).all.S₀) :
    ((subspaceGauge p r h V eq).g₀.index i).val =
      ContinuousMap.inclusion h i.val ∧
    (subspaceGauge p r h V eq).g₀.factor i = 1 := by
  subst V
  exact ⟨rfl,rfl⟩

def inclGauge (h : S ⊆ X) :
    (cells (p.comp (ContinuousMap.inclusion h)) r).all.Gauge (part p r (Subtype.val ⁻¹' S)) :=
  subspaceGauge p r h _ (congrArg (part p r) (range_incl h).symm)

theorem inclGauge_equiv (h : S ⊆ X) :
    (inclGauge p r h).equiv = inclusionEquiv r p h := by
  have aux (U : Set ↥X) (hu : U = range (ContinuousMap.inclusion h)) :
      (subspaceGauge p r h (part p r U) (congrArg (part p r) hu)).equiv =
      Eq.mpr (congrArg (fun A => (cells (p.comp (ContinuousMap.inclusion h)) r).all.H₁
        ≃ₗ[Coeff] (part p r A).H₁) hu)
        (embeddingEquiv p r _ (IsEmbedding.inclusion h)) := by
    subst U
    rfl
  exact aux _ (range_incl h).symm

theorem inclGauge_equiv₀ (h : S ⊆ X) :
    (inclGauge p r h).equiv₀ = inclusionEquiv₀ r p h := by
  have aux (U : Set ↥X) (hu : U = range (ContinuousMap.inclusion h)) :
      (subspaceGauge p r h (part p r U) (congrArg (part p r) hu)).equiv₀ =
      Eq.mpr (congrArg (fun A => (cells (p.comp (ContinuousMap.inclusion h)) r).all.complex.H₀
        ≃ₗ[Coeff] (part p r A).complex.H₀) hu)
        (embeddingEquiv₀ p r _ (IsEmbedding.inclusion h)) := by
    subst U
    rfl
  exact aux _ (range_incl h).symm

def incl (h : S ⊆ X) :
    (cells (p.comp (ContinuousMap.inclusion h)) r).all.H₁ →ₗ[Coeff] (cells p r).all.H₁ :=
  (part p r (Subtype.val ⁻¹' S)).toAll.induced.comp (inclusionEquiv r p h).toLinearMap

def incl₀ (h : S ⊆ X) :
    (cells (p.comp (ContinuousMap.inclusion h)) r).all.complex.H₀ →ₗ[Coeff]
      (cells p r).all.complex.H₀ :=
  (part p r (Subtype.val ⁻¹' S)).toAll.induced₀.comp (inclusionEquiv₀ r p h).toLinearMap

/-- Identifying a nested subspace inside the ambient complex commutes
with inclusion from the smaller subspace. The target part may be specified
by a propositionally equal expression, such as a binary intersection. -/
theorem incl_natural (h : T ⊆ X) (k : S ⊆ T)
    (V : (cells p r).Part) (he : V = part p r (range (ContinuousMap.inclusion (k.trans h))))
    (h₂ : V.S₂ ⊆ (part p r (Subtype.val ⁻¹' T)).S₂)
    (h₁ : V.S₁ ⊆ (part p r (Subtype.val ⁻¹' T)).S₁)
    (h₀ : V.S₀ ⊆ (part p r (Subtype.val ⁻¹' T)).S₀)
    (z : (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.H₁) :
    inclusionEquiv r p h (incl (p.comp (ContinuousMap.inclusion h)) r k z) =
      (V.incl _ h₂ h₁ h₀).induced ((subspaceGauge p r (k.trans h) V he).equiv z) := by
  let q := p.comp (ContinuousMap.inclusion h)
  let g := inclGauge q r k
  let f := inclGauge p r h
  let d := subspaceGauge p r (k.trans h) V he
  obtain ⟨x,hx,rfl⟩ := (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.represent z
  rw [← inclGauge_equiv,incl,← inclGauge_equiv]
  change f.map.induced ((part q r (Subtype.val ⁻¹' S)).toAll.induced (g.map.induced ((cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.cls x hx))) =
    (V.incl _ h₂ h₁ h₀).induced (d.map.induced ((cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.cls x hx))
  erw [MV.Map.induced_cls,MV.Map.induced_cls]
  apply congrArg (Submodule.Quotient.mk (p := (part p r (Subtype.val ⁻¹' T)).complex.boundaries))
  apply Subtype.ext
  refine g.g₁.act_comp_incl f.g₁ d.g₁ (Set.subset_univ _) h₁ ?_ ?_ x
  · intro i
    refine (subspace_g₁ p r h _ (congrArg (part p r) (range_incl h).symm) _).1.trans ?_
    refine Eq.trans ?_ (subspace_g₁ p r (k.trans h) V he i).1.symm
    exact congrArg (Restriction.push (ContinuousMap.inclusion h))
      (subspace_g₁ q r k _ (congrArg (part q r) (range_incl k).symm) i).1
  · intro i
    have hf : ∀ a, f.g₁.factor a = 1 :=
      fun a => (subspace_g₁ p r h _ (congrArg (part p r) (range_incl h).symm) a).2
    rw [hf,one_mul]
    exact (subspace_g₁ q r k _ (congrArg (part q r) (range_incl k).symm) i).2.trans
      (subspace_g₁ p r (k.trans h) V he i).2.symm

theorem incl_natural₀ (h : T ⊆ X) (k : S ⊆ T)
    (V : (cells p r).Part) (he : V = part p r (range (ContinuousMap.inclusion (k.trans h))))
    (h₂ : V.S₂ ⊆ (part p r (Subtype.val ⁻¹' T)).S₂)
    (h₁ : V.S₁ ⊆ (part p r (Subtype.val ⁻¹' T)).S₁)
    (h₀ : V.S₀ ⊆ (part p r (Subtype.val ⁻¹' T)).S₀)
    (z : (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.H₀) :
    inclusionEquiv₀ r p h (incl₀ (p.comp (ContinuousMap.inclusion h)) r k z) =
      (V.incl _ h₂ h₁ h₀).induced₀ ((subspaceGauge p r (k.trans h) V he).equiv₀ z) := by
  let q := p.comp (ContinuousMap.inclusion h)
  let g := inclGauge q r k
  let f := inclGauge p r h
  let d := subspaceGauge p r (k.trans h) V he
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.d₁) z
  rw [← inclGauge_equiv₀,incl₀,← inclGauge_equiv₀]
  change f.map.induced₀ ((part q r (Subtype.val ⁻¹' S)).toAll.induced₀ (g.map.induced₀ (Submodule.Quotient.mk x))) =
    (V.incl _ h₂ h₁ h₀).induced₀ (d.map.induced₀ (Submodule.Quotient.mk x))
  erw [MV.Map.induced₀_mk,MV.Map.induced₀_mk]
  apply congrArg (Submodule.Quotient.mk (p := LinearMap.range (part p r (Subtype.val ⁻¹' T)).complex.d₁))
  refine g.g₀.act_comp_incl f.g₀ d.g₀ (Set.subset_univ _) h₀ ?_ ?_ x
  · intro i
    refine (subspace_g₀ p r h _ (congrArg (part p r) (range_incl h).symm) _).1.trans ?_
    refine Eq.trans ?_ (subspace_g₀ p r (k.trans h) V he i).1.symm
    exact congrArg (ContinuousMap.inclusion h)
      (subspace_g₀ q r k _ (congrArg (part q r) (range_incl k).symm) i).1
  · intro i
    have hf : ∀ a, f.g₀.factor a = 1 :=
      fun a => (subspace_g₀ p r h _ (congrArg (part p r) (range_incl h).symm) a).2
    rw [hf,one_mul]
    exact (subspace_g₀ q r k _ (congrArg (part q r) (range_incl k).symm) i).2.trans
      (subspace_g₀ p r (k.trans h) V he i).2.symm

theorem incl_comp (h : T ⊆ X) (k : S ⊆ T)
    (z : (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.H₁) :
    incl p r h (incl (p.comp (ContinuousMap.inclusion h)) r k z) =
      incl p r (k.trans h) z := by
  let V := part p r (Subtype.val ⁻¹' S)
  let W := part p r (Subtype.val ⁻¹' T)
  have h₀ : V.S₀ ⊆ W.S₀ := preimage_mono k
  have h₁ : V.S₁ ⊆ W.S₁ := fun _ a => Set.Subset.trans a h₀
  have h₂ : V.S₂ ⊆ W.S₂ := fun _ a => Set.Subset.trans a h₀
  have ht := incl_natural p r h k V (congrArg (part p r) (range_incl _).symm) h₂ h₁ h₀ z
  refine (congrArg W.toAll.induced ht).trans ?_
  refine (V.incl_trans W (cells p r).all h₂ h₁ h₀ (Set.subset_univ _)
    (Set.subset_univ _) (Set.subset_univ _) ((inclGauge p r (k.trans h)).equiv z)).trans ?_
  exact congrArg V.toAll.induced (congrArg (fun e => e z) (inclGauge_equiv p r (k.trans h)))

theorem incl_comp₀ (h : T ⊆ X) (k : S ⊆ T)
    (z : (cells (p.comp (ContinuousMap.inclusion (k.trans h))) r).all.complex.H₀) :
    incl₀ p r h (incl₀ (p.comp (ContinuousMap.inclusion h)) r k z) =
      incl₀ p r (k.trans h) z := by
  let V := part p r (Subtype.val ⁻¹' S)
  let W := part p r (Subtype.val ⁻¹' T)
  have h₀ : V.S₀ ⊆ W.S₀ := preimage_mono k
  have h₁ : V.S₁ ⊆ W.S₁ := fun _ a => Set.Subset.trans a h₀
  have h₂ : V.S₂ ⊆ W.S₂ := fun _ a => Set.Subset.trans a h₀
  have ht := incl_natural₀ p r h k V (congrArg (part p r) (range_incl _).symm) h₂ h₁ h₀ z
  refine (congrArg W.toAll.induced₀ ht).trans ?_
  refine (V.incl_trans₀ W (cells p r).all h₂ h₁ h₀ (Set.subset_univ _)
    (Set.subset_univ _) (Set.subset_univ _) ((inclGauge p r (k.trans h)).equiv₀ z)).trans ?_
  exact congrArg V.toAll.induced₀ (congrArg (fun e => e z) (inclGauge_equiv₀ p r (k.trans h)))

end Energy
end
end WildKnot
