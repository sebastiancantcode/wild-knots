module

public import WildKnot.GraphPartIncl

@[expose] public section

/-!
# Naturality of inclusion under change of frame and subdivision

On each input simplex the index map and multiplier must agree on
the smaller part. This suffices even on the completed spaces.
-/

namespace WildKnot.Chains
noncomputable section

namespace Gauge

variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ}
  {V W : Set ι} {V' W' : Set κ}

theorem act_incl (g : Gauge w v V V') (f : Gauge w v W W')
    (h : V ⊆ W) (k : V' ⊆ W')
    (he : ∀ i : V, (f.index ⟨i.val,h i.property⟩).val = (g.index i).val)
    (hf : ∀ i : V, f.factor ⟨i.val,h i.property⟩ = g.factor i)
    (x : supported w V) :
    f.act (Submodule.inclusion (supported_mono w h) x) =
      Submodule.inclusion (supported_mono v k) (g.act x) := by
  apply ext_on
  intro j
  obtain ⟨i,rfl⟩ := f.index.surjective j
  rw [f.act_at]
  change f.factor i * x.val.val i.val = (g.act x).val.val (f.index i).val
  by_cases hi : i.val ∈ V
  · let z : V := ⟨i.val,hi⟩
    have hidx : (f.index i).val = (g.index z).val := he z
    have hfac : f.factor i = g.factor z := hf z
    rw [hidx,hfac,g.act_at]
  · have ho : (f.index i).val ∉ V' := by
      intro hm
      obtain ⟨z,hz⟩ := g.index.surjective ⟨_,hm⟩
      have hx : f.index ⟨z.val,h z.property⟩ = f.index i :=
        Subtype.ext ((he z).trans (congrArg Subtype.val hz))
      have heq : z.val = i.val := congrArg Subtype.val (f.index.injective hx)
      exact hi (heq ▸ z.property)
    rw [x.property _ hi,mul_zero,(g.act x).property _ ho]

end Gauge

namespace Cells.Part
variable {D E : Cells} {V W : D.Part} {V' W' : E.Part}
  (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
  (k₂ : V'.S₂ ⊆ W'.S₂) (k₁ : V'.S₁ ⊆ W'.S₁) (k₀ : V'.S₀ ⊆ W'.S₀)

theorem Gauge.incl_natural (g : V.Gauge V') (f : W.Gauge W')
    (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
    (k₂ : V'.S₂ ⊆ W'.S₂) (k₁ : V'.S₁ ⊆ W'.S₁) (k₀ : V'.S₀ ⊆ W'.S₀)
    (he : ∀ i : V.S₁, (f.g₁.index ⟨i.val,h₁ i.property⟩).val = (g.g₁.index i).val)
    (hf : ∀ i : V.S₁, f.g₁.factor ⟨i.val,h₁ i.property⟩ = g.g₁.factor i)
    (z : V.H₁) :
    f.equiv ((V.incl W h₂ h₁ h₀).induced z) = (V'.incl W' k₂ k₁ k₀).induced (g.equiv z) := by
  obtain ⟨x,hx,rfl⟩ := V.complex.represent z
  change f.map.induced ((V.incl W h₂ h₁ h₀).induced _) =
    (V'.incl W' k₂ k₁ k₀).induced (g.map.induced _)
  rw [MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls]
  apply congrArg (Submodule.Quotient.mk (p := W'.complex.boundaries))
  exact Subtype.ext (g.g₁.act_incl f.g₁ h₁ k₁ he hf x)

theorem Gauge.incl_natural₀ (g : V.Gauge V') (f : W.Gauge W')
    (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
    (k₂ : V'.S₂ ⊆ W'.S₂) (k₁ : V'.S₁ ⊆ W'.S₁) (k₀ : V'.S₀ ⊆ W'.S₀)
    (he : ∀ i : V.S₀, (f.g₀.index ⟨i.val,h₀ i.property⟩).val = (g.g₀.index i).val)
    (hf : ∀ i : V.S₀, f.g₀.factor ⟨i.val,h₀ i.property⟩ = g.g₀.factor i)
    (z : V.complex.H₀) :
    f.equiv₀ ((V.incl W h₂ h₁ h₀).induced₀ z) =
      (V'.incl W' k₂ k₁ k₀).induced₀ (g.equiv₀ z) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range V.complex.d₁) z
  change f.map.induced₀ ((V.incl W h₂ h₁ h₀).induced₀ _) =
    (V'.incl W' k₂ k₁ k₀).induced₀ (g.map.induced₀ _)
  rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk,MV.Map.induced₀_mk,MV.Map.induced₀_mk]
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range W'.complex.d₁))
    (g.g₀.act_incl f.g₀ h₀ k₀ he hf x)

variable {V' W' : D.Part}

theorem Refinement.incl_natural (g : V.Refinement V') (f : W.Refinement W')
    (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
    (k₂ : V'.S₂ ⊆ W'.S₂) (k₁ : V'.S₁ ⊆ W'.S₁) (k₀ : V'.S₀ ⊆ W'.S₀)
    (z : V.H₁) :
    f.equiv ((V.incl W h₂ h₁ h₀).induced z) = (V'.incl W' k₂ k₁ k₀).induced (g.equiv z) := by
  obtain ⟨x,hx,rfl⟩ := V.complex.represent z
  rfl

theorem Refinement.incl_natural₀ (g : V.Refinement V') (f : W.Refinement W')
    (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
    (k₂ : V'.S₂ ⊆ W'.S₂) (k₁ : V'.S₁ ⊆ W'.S₁) (k₀ : V'.S₀ ⊆ W'.S₀)
    (hg : V'.S₀ ⊆ V.S₀) (hg' : W'.S₀ ⊆ W.S₀)
    (z : V.complex.H₀) :
    f.equiv₀ hg' ((V.incl W h₂ h₁ h₀).induced₀ z) =
      (V'.incl W' k₂ k₁ k₀).induced₀ (g.equiv₀ hg z) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range V.complex.d₁) z
  rfl

end Cells.Part
end
end WildKnot.Chains
