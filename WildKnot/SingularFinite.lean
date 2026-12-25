module

public import WildKnot.SubcomplexTransport

@[expose] public section

/-!
# Finite chains inside the Laurent completion

The word finite here refers to the support on simplices. Individual
coefficients can be arbitrary Laurent series. Every finite-column operator
preserves this subspace, hence inclusion is a map of chain complexes.
-/

namespace WildKnot.Chains
noncomputable section

variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {S : Set ι} {s : ℝ}

def finSupp (w : ι → ℝ) : Submodule Coeff (space w) where
  carrier := {x | (Function.support x.val).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    apply (hx.union hy).subset
    intro i hi
    by_contra h
    have hx' : x.val i = 0 := by_contra (fun h' => h (Or.inl h'))
    have hy' : y.val i = 0 := by_contra (fun h' => h (Or.inr h'))
    exact hi (by change x.val i + y.val i = 0; rw [hx',hy',add_zero])
  smul_mem' := by
    intro c x hx
    exact hx.subset fun i hi => right_ne_zero_of_mul hi

theorem finite_of_supported (hS : S.Finite) {x : space w} (hx : x ∈ supported w S) :
    x ∈ finSupp w :=
  hS.subset fun i hi => by_contra (fun h => hi (hx i h))

theorem atom_supported {i : ι} (hi : i ∈ S) : atom w i ∈ supported w S := by
  classical
  intro j hj
  rw [atom_val,ite_eq_right]
  exact fun e => hj (e.symm ▸ hi)

theorem atom_finSupp (w : ι → ℝ) (i : ι) : atom w i ∈ finSupp w :=
  finite_of_supported (Set.finite_singleton i) (atom_supported rfl)

theorem Operator.maps_finSupp (A : Operator w v s) {x : space w} (hx : x ∈ finSupp w) :
    A.linear x ∈ finSupp v := by
  have h : (Function.support x.val).Finite := hx
  let := h.fintype
  rw [decompose h x Set.Subset.rfl,map_sum]
  apply (finSupp v).sum_mem
  intro i _
  rw [map_smul]
  apply (finSupp v).smul_mem
  have he : (A.linear (atom w i.val)).val = A.entry i.val :=
    funext (A.column i.val)
  change (Function.support (A.linear (atom w i.val)).val).Finite
  rw [he]
  exact A.finite _

def finiteChains (w : ι → ℝ) (S : Set ι) := finSupp w ⊓ supported w S

def finiteInclusion (w : ι → ℝ) (S : Set ι) : finiteChains w S →ₗ[Coeff] supported w S :=
  Submodule.inclusion inf_le_right

def finiteAtom (w : ι → ℝ) (i : S) : finiteChains w S :=
  ⟨atom w i.val,atom_finSupp _ _,atom_supported i.property⟩

/-- The ordinary free vector space on the allowed simplex indices. -/
def finiteChainsEquiv (w : ι → ℝ) (S : Set ι) :
    (S →₀ Coeff) ≃ₗ[Coeff] finiteChains w S := by
  let F := Finsupp.linearCombination Coeff (finiteAtom (S := S) w)
  have he (x : S →₀ Coeff) (i : S) : (F x).val.val i.val = x i := by
    classical
    rw [show F x = ∑ j ∈ x.support, x j • finiteAtom w j from rfl,
      Submodule.coe_sum,Submodule.coe_sum,Finset.sum_apply]
    simp only [Submodule.coe_smul,Pi.smul_apply,finiteAtom,atom_val,
      Subtype.val_inj,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
    exact Eq.symm
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y h
    ext i
    rw [← he,← he,h]
  · intro y
    have hf : (Function.support y.val.val).Finite := y.property.1
    let x : S →₀ Coeff := Finsupp.ofSupportFinite (fun i : S => y.val.val i.val)
      (hf.preimage (Set.injOn_of_injective Subtype.val_injective))
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    funext i
    by_cases hi : i ∈ S
    · exact he x ⟨i,hi⟩
    · exact ((F x).property.2 i hi).trans (y.property.2 i hi).symm

def Operator.finiteRestrict (A : Operator w v s) {S : Set ι} {T : Set κ}
    (h : ∀ i ∈ S, ∀ j, A.entry i j ≠ 0 → j ∈ T) :
    finiteChains w S →ₗ[Coeff] finiteChains v T :=
  (A.linear.comp (finiteChains w S).subtype).codRestrict _ fun x =>
    ⟨A.maps_finSupp x.property.1,A.maps_supported h x.property.2⟩

namespace Cells.Part
variable {D : Cells} (V : D.Part)

abbrev finiteComplex : MV.Chain where
  C₀ := finiteChains D.w₀ V.S₀
  C₁ := finiteChains D.w₁ V.S₁
  C₂ := finiteChains D.w₂ V.S₂
  d₁ := D.d₁.finiteRestrict V.face₁
  d₂ := D.d₂.finiteRestrict V.face₂
  sq x := Subtype.ext (D.square x.val)

def includeFinite : MV.Map V.finiteComplex V.complex where
  f₀ := finiteInclusion D.w₀ V.S₀
  f₁ := finiteInclusion D.w₁ V.S₁
  f₂ := finiteInclusion D.w₂ V.S₂
  comm₁ _ := rfl
  comm₂ _ := rfl

end Cells.Part
end
end WildKnot.Chains
