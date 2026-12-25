module

public import WildKnot.SingularFinite

@[expose] public section

/-!
# Extending finite boundary maps to the Laurent completion

A finite-support chain is included coefficientwise in the completed space.
For any linear map satisfying the weight bound on basis vectors, the
completed operator agrees with the original map there. This suffices to
check the chain identity on the completion.
-/

namespace WildKnot.Chains
noncomputable section

variable {ι κ ρ : Type}

def pack (w : ι → ℝ) : (ι →₀ Coeff) →ₗ[Coeff] space w where
  toFun x := ⟨x,fun _ => (show (Function.support x).Finite from x.hasFiniteSupport).subset fun _ hx => hx.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pack_val (w : ι → ℝ) (x : ι →₀ Coeff) (i : ι) :
    (pack w x).val i = x i := rfl

theorem pack_injective (w : ι → ℝ) : Function.Injective (pack w) := by
  intro x y h
  ext1 i
  exact congrArg (fun z : space w => z.val i) h

theorem pack_single (w : ι → ℝ) (i : ι) :
    pack w (Finsupp.single i 1) = atom w i := by
  classical
  apply Subtype.ext
  funext j
  rw [pack_val,Finsupp.single_apply,atom_val]
  simp [eq_comm]

theorem pack_finSupp (w : ι → ℝ) (x : ι →₀ Coeff) : pack w x ∈ finSupp w := x.hasFiniteSupport

theorem pack_supported (w : ι → ℝ) (S : Set ι) (x : ι →₀ Coeff) :
    pack w x ∈ supported w S ↔ x ∈ Finsupp.supported Coeff Coeff S :=
  (Finsupp.mem_supported' _ _).symm

def packAll (w : ι → ℝ) : (ι →₀ Coeff) ≃ₗ[Coeff] finiteChains w Set.univ where
  toFun x := ⟨pack w x,pack_finSupp w x,fun _ h => (h trivial).elim⟩
  invFun x := Finsupp.ofSupportFinite x.val.val x.property.1
  left_inv x := by ext; rfl
  right_inv x := by apply Subtype.ext;apply Subtype.ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packOn (w : ι → ℝ) (S : Set ι) :
    Finsupp.supported Coeff Coeff S ≃ₗ[Coeff] finiteChains w S where
  toFun x := ⟨pack w x.val,pack_finSupp _ _,(pack_supported _ _ _).mpr x.property⟩
  invFun x := ⟨Finsupp.ofSupportFinite x.val.val x.property.1,
    (Finsupp.mem_supported' _ _).mpr x.property.2⟩
  left_inv x := by apply Subtype.ext;ext; rfl
  right_inv x := by apply Subtype.ext;apply Subtype.ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendOperator (w : ι → ℝ) (v : κ → ℝ)
    (D : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (hD : ∀ i j, D (Finsupp.single i 1) j ≠ 0 →
      w i ≤ v j + ((D (Finsupp.single i 1) j).order : ℝ)) : Operator w v 0 where
  entry i := D (Finsupp.single i 1)
  finite i := (D (Finsupp.single i 1)).hasFiniteSupport
  bound i j h := by rw [add_zero];exact hD i j h

theorem extendOperator_pack (w : ι → ℝ) (v : κ → ℝ)
    (D : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (hD : ∀ i j, D (Finsupp.single i 1) j ≠ 0 →
      w i ≤ v j + ((D (Finsupp.single i 1) j).order : ℝ)) (x : ι →₀ Coeff) :
    (extendOperator w v D hD).linear (pack w x) = pack v (D x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single i c =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,pack_single]
    exact congrArg (c • ·) (Subtype.ext (funext ((extendOperator w v D hD).column i)))

def extendCells (w : ι → ℝ) (v : κ → ℝ) (u : ρ → ℝ)
    (D : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (B : (κ →₀ Coeff) →ₗ[Coeff] (ρ →₀ Coeff)) (sq : ∀ x, B (D x) = 0)
    (hD : ∀ i j, D (Finsupp.single i 1) j ≠ 0 →
      w i ≤ v j + ((D (Finsupp.single i 1) j).order : ℝ))
    (hB : ∀ i j, B (Finsupp.single i 1) j ≠ 0 →
      v i ≤ u j + ((B (Finsupp.single i 1) j).order : ℝ)) : Cells where
  I₂ := ι
  I₁ := κ
  I₀ := ρ
  w₂ := w
  w₁ := v
  w₀ := u
  d₂ := extendOperator w v D hD
  d₁ := extendOperator v u B hB
  sq i := by
    classical
    have he : coordinates w (pack w (Finsupp.single i.1 (HahnSeries.single i.2 1))) = gen w i := by
      apply ext_coord
      intro j
      rw [at_coord,pack_val,Finsupp.single_apply,show i = (i.1,i.2) from rfl,at_gen]
      simp [eq_comm]
    rw [← he,← Operator.coordinates_linear,← Operator.coordinates_linear,
      extendOperator_pack,extendOperator_pack,sq,map_zero,map_zero]

end
end WildKnot.Chains
