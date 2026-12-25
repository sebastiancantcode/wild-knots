module

public import WildKnot.SingularRanks

@[expose] public section

/-!
# Unsigned inclusions of completed chain subcomplexes

All three maps are the literal inclusions, so the induced maps in
degrees zero and one compose without any choice of representatives.
-/

namespace WildKnot.Chains.Cells.Part
noncomputable section

variable {D : Cells} (V W Z : D.Part)

def incl (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀) :
    MV.Map V.complex W.complex where
  f₂ := Submodule.inclusion (supported_mono D.w₂ h₂)
  f₁ := Submodule.inclusion (supported_mono D.w₁ h₁)
  f₀ := Submodule.inclusion (supported_mono D.w₀ h₀)
  comm₂ _ := rfl
  comm₁ _ := rfl

abbrev toAll : MV.Map V.complex D.all.complex :=
  V.incl D.all (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)

abbrev interLeft : MV.Map (V.inter W).complex V.complex :=
  (V.inter W).incl V Set.inter_subset_left Set.inter_subset_left Set.inter_subset_left

abbrev interRight : MV.Map (V.inter W).complex W.complex :=
  (V.inter W).incl W Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right

variable (h₂ : V.S₂ ⊆ W.S₂) (h₁ : V.S₁ ⊆ W.S₁) (h₀ : V.S₀ ⊆ W.S₀)
  (k₂ : W.S₂ ⊆ Z.S₂) (k₁ : W.S₁ ⊆ Z.S₁) (k₀ : W.S₀ ⊆ Z.S₀)

theorem incl_trans (x : V.H₁) :
    (W.incl Z k₂ k₁ k₀).induced ((V.incl W h₂ h₁ h₀).induced x) =
      (V.incl Z (h₂.trans k₂) (h₁.trans k₁) (h₀.trans k₀)).induced x := by
  obtain ⟨v,hv,rfl⟩ := V.complex.represent x
  rw [MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls]
  rfl

theorem incl_trans₀ (x : V.complex.H₀) :
    (W.incl Z k₂ k₁ k₀).induced₀ ((V.incl W h₂ h₁ h₀).induced₀ x) =
      (V.incl Z (h₂.trans k₂) (h₁.trans k₁) (h₀.trans k₀)).induced₀ x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range V.complex.d₁) x
  rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk,MV.Map.induced₀_mk]
  rfl

end
end WildKnot.Chains.Cells.Part
