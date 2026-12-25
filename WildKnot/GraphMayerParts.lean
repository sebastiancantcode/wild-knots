module

public import WildKnot.GraphMayer

@[expose] public section

/-!
# Comparing two cuts via the unsigned inclusion maps

The sign on the second summand is inserted in both comparisons. Neither
vanishing nor finite generation of the first homology of the intersection
is assumed.
-/

namespace WildKnot
noncomputable section

namespace MV.Chain

variable (A B : MV.Chain)

def split₀ : (A.prod B).H₀ →ₗ[Coeff] A.H₀ × B.H₀ :=
  (A.fst B).induced₀.prod (A.snd B).induced₀

theorem split₀_bijective : Function.Bijective (A.split₀ B) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (A.prod B).d₁) u
    have h₁ : (A.fst B).induced₀ (Submodule.Quotient.mk x) = 0 := congrArg Prod.fst hu
    have h₂ : (A.snd B).induced₀ (Submodule.Quotient.mk x) = 0 := congrArg Prod.snd hu
    rw [Map.induced₀_mk,Submodule.Quotient.mk_eq_zero] at h₁ h₂
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨y,hy⟩ := h₁
    obtain ⟨z,hz⟩ := h₂
    exact ⟨(y,z), Prod.ext hy hz⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.d₁) a
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range B.d₁) b
    exact ⟨Submodule.Quotient.mk (x,y),Prod.ext ((A.fst B).induced₀_mk _) ((A.snd B).induced₀_mk _)⟩

def prodEquiv₀ : (A.prod B).H₀ ≃ₗ[Coeff] A.H₀ × B.H₀ :=
  LinearEquiv.ofBijective _ (A.split₀_bijective B)

end MV.Chain

namespace Chains.Cells.Part
variable {D D' : Cells} (W I : D.Part) (W' I' : D'.Part)

theorem fromInter_prod (z : (W.inter I).H₁) :
    (W.complex.prodEquiv I.complex) ((W.fromInter I).induced z) =
    ((W.interLeft I).induced z,-(W.interRight I).induced z) := by
  obtain ⟨x,hx,rfl⟩ := (W.inter I).complex.represent z
  apply Prod.ext
  · rfl
  · change (W.complex.snd I.complex).induced ((W.fromInter I).induced _) = -_
    rw [MV.Map.induced_cls,MV.Map.induced_cls,MV.Map.induced_cls]
    rfl

theorem fromInter_prod₀ (z : (W.inter I).complex.H₀) :
    (W.complex.prodEquiv₀ I.complex) ((W.fromInter I).induced₀ z) =
    ((W.interLeft I).induced₀ z,-(W.interRight I).induced₀ z) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (W.inter I).complex.d₁) z
  apply Prod.ext
  · rfl
  · change (W.complex.snd I.complex).induced₀ ((W.fromInter I).induced₀ _) = -_
    rw [MV.Map.induced₀_mk,MV.Map.induced₀_mk,MV.Map.induced₀_mk]
    rfl

theorem unionFinite [Module.Finite Coeff W.H₁] [Module.Finite Coeff I.H₁]
    [Module.Finite Coeff (W.inter I).complex.H₀] :
    Module.Finite Coeff (W.union I).H₁ := by
  let : Module.Finite Coeff (W.complex.prod I.complex).H₁ :=
    Module.Finite.equiv (W.complex.prodEquiv I.complex).symm
  exact (W.short I).finite₁

theorem interFinite₀ [Module.Finite Coeff W.complex.H₀] [Module.Finite Coeff I.complex.H₀]
    [Module.Finite Coeff (W.union I).H₁] :
    Module.Finite Coeff (W.inter I).complex.H₀ := by
  let : Module.Finite Coeff (W.complex.prod I.complex).H₀ :=
    Module.Finite.equiv (W.complex.prodEquiv₀ I.complex).symm
  obtain ⟨δ,_,hd⟩ := (W.short I).connecting_exact
  have he : Function.Exact δ (W.fromInter I).induced₀.rangeRestrict :=
    fun z => by rw [← hd z]; exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  exact Module.Finite.of_exact he (LinearMap.range_eq_top.mp
    (W.fromInter I).induced₀.range_rangeRestrict)

def unionEquiv
    (w₁ : W.H₁ ≃ₗ[Coeff] W'.H₁) (i₁ : I.H₁ ≃ₗ[Coeff] I'.H₁)
    (s₁ : (W.inter I).H₁ ≃ₗ[Coeff] (W'.inter I').H₁)
    (w₀ : W.complex.H₀ ≃ₗ[Coeff] W'.complex.H₀)
    (i₀ : I.complex.H₀ ≃ₗ[Coeff] I'.complex.H₀)
    (s₀ : (W.inter I).complex.H₀ ≃ₗ[Coeff] (W'.inter I').complex.H₀)
    (left₁ : ∀ z, w₁ ((W.interLeft I).induced z) = (W'.interLeft I').induced (s₁ z))
    (right₁ : ∀ z, i₁ ((W.interRight I).induced z) = (W'.interRight I').induced (s₁ z))
    (left₀ : ∀ z, w₀ ((W.interLeft I).induced₀ z) = (W'.interLeft I').induced₀ (s₀ z))
    (right₀ : ∀ z, i₀ ((W.interRight I).induced₀ z) = (W'.interRight I').induced₀ (s₀ z)) :
    (W.union I).H₁ ≃ₗ[Coeff] (W'.union I').H₁ := by
  let a := W.complex.prodEquiv I.complex
  let b := W'.complex.prodEquiv I'.complex
  let a₀ := W.complex.prodEquiv₀ I.complex
  let b₀ := W'.complex.prodEquiv₀ I'.complex
  refine (W.short I).congr₁ (W'.short I') s₁ (a.trans ((w₁.prodCongr i₁).trans b.symm))
    s₀ (a₀.trans ((w₀.prodCongr i₀).trans b₀.symm)) ?_ ?_
  · intro z
    apply b.injective
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    change (w₁.prodCongr i₁) ((W.complex.prodEquiv I.complex) _) =
      (W'.complex.prodEquiv I'.complex) _
    rw [fromInter_prod,fromInter_prod]
    exact Prod.ext (left₁ z) ((map_neg i₁ _).trans (congrArg Neg.neg (right₁ z)))
  · intro z
    apply b₀.injective
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    change (w₀.prodCongr i₀) ((W.complex.prodEquiv₀ I.complex) _) =
      (W'.complex.prodEquiv₀ I'.complex) _
    rw [fromInter_prod₀,fromInter_prod₀]
    exact Prod.ext (left₀ z) ((map_neg i₀ _).trans (congrArg Neg.neg (right₀ z)))

end Chains.Cells.Part
end
end WildKnot
