module

public import WildKnot.Coefficients
public import WildKnot.Gluing
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A finite certificate for the fake Mazur diagram

The nine generators are in order p₀,…,p₅,b₀,b₁,b₂. We prove nonvanishing of
the first homology of the specified matrix complex, for both choices of meridian
convention. Identifying this complex with the geometric pattern is separate.
-/

namespace WildKnot.Pattern

noncomputable section

abbrev Arc := Fin 9
abbrev C₁ := Vec 9

def basis (i : Arc) : C₁ := Pi.single i 1

def pairing (x : C₁) : C₁ →ₗ[Coeff] Coeff :=
  ∑ i : Arc, x i • (LinearMap.proj i : C₁ →ₗ[Coeff] Coeff)

@[simp] theorem pairing_basis (x : C₁) (i : Arc) : pairing x (basis i) = x i := by
  simp [pairing, basis, LinearMap.sum_apply, Pi.single_apply]

def meridians (T S : Coeff) : C₁ :=
  ![T-1, T-1, T-1, T-1, T-1, T-1, S-1, S-1, S-1]

/-- The positive and negative conjugation rules evaluated on formal generators.
The same expression can be evaluated on the values of a functional. -/
def rows {V : Type*} [AddCommGroup V] [Module Coeff V]
    (T S : Coeff) (x : Arc → V) : Arc → V :=
  ![x 1 - (S • x 0 + (1-T) • x 6),
    x 2 - (T⁻¹ • x 1 + (1-T⁻¹) • x 4),
    x 3 - (S⁻¹ • x 2 - ((1-T)*S⁻¹) • x 6),
    x 4 - (T⁻¹ • x 3 + (1-T⁻¹) • x 2),
    x 5 - (S • x 4 + (1-T) • x 6),
    x 0 - (T • x 5 + (1-T) • x 1),
    x 7 - (T⁻¹ • x 6 - (T⁻¹*(1-S)) • x 2),
    x 8 - (T • x 7 + (1-S) • x 5),
    x 6 - (T • x 8 + (1-S) • x 1)]

def boundaries (T S : Coeff) : Submodule Coeff C₁ :=
  Submodule.span Coeff (Set.range (rows T S basis))

def cycles (T S : Coeff) : Submodule Coeff C₁ :=
  LinearMap.ker (pairing (meridians T S))

/-- The presentation complex in degree one. -/
abbrev H₁ (T S : Coeff) :=
  ↥(cycles T S) ⧸ (boundaries T S).comap (cycles T S).subtype

theorem annihilates {T S : Coeff} {x : C₁} (hx : ∀ i, rows T S x i = 0) :
    boundaries T S ≤ LinearMap.ker (pairing x) := by
  rw [boundaries, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hx i]
  fin_cases i <;> simp [rows]

theorem chain_condition (T S : Coeff) (hT : T ≠ 0) (hS : S ≠ 0) :
    boundaries T S ≤ cycles T S := by
  apply annihilates
  intro i
  fin_cases i <;> simp [rows, meridians] <;> field_simp <;> ring

theorem detected {T S : Coeff} (hS : S ≠ 1) (x : C₁)
    (h₀ : x 0 = 1) (h₆ : x 6 = 0) (hx : ∀ i, rows T S x i = 0) :
    Nontrivial (H₁ T S) := by
  let z := (S-1) • basis 0 - (T-1) • basis 6
  have hz : z ∈ cycles T S := by
    rw [cycles, LinearMap.mem_ker]
    simp [z, meridians, mul_comm]
  have hne : pairing x z ≠ 0 := by
    simpa [z,h₀,h₆] using sub_ne_zero.mpr hS
  let z' : cycles T S := ⟨z,hz⟩
  refine ⟨⟨Submodule.Quotient.mk z', 0, fun e => hne ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at e
  exact annihilates hx e

theorem forward {T : Coeff} (ht : T ≠ 0) (hs : 1 - T⁻¹ ≠ 0) :
    Nontrivial (H₁ T (1 - T⁻¹)) := by
  let q := T⁻¹
  let S := 1 - q
  have hq : q ≠ 0 := inv_ne_zero ht
  have he : S ≠ 1 := by simpa [S] using hq
  have hS : S ≠ 0 := hs
  let x : C₁ := ![1,S,1,S⁻¹,S+q/S,1-q*S,0,-q^2,-S*q^2]
  have ht1 : T - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (by simp [h]))
  apply detected he x rfl rfl
  intro i
  fin_cases i <;> simp [rows, x, S, q] <;> field_simp <;> ring

/-- A second certificate for the reciprocal character avoids twisted duality. -/
theorem reciprocal {T : Coeff} (ht : T ≠ 0) (hs : 1 - T⁻¹ ≠ 0) :
    Nontrivial (H₁ T⁻¹ (1 - T⁻¹)⁻¹) := by
  let R := (1 - T⁻¹)⁻¹
  have hR : R ≠ 1 := by simpa [R] using ht
  let x : C₁ := ![1,R,T*R,T,0,0,0,T*R^2,R^2]
  have ht1 : T - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (by simp [h]))
  apply detected hR x rfl rfl
  intro i
  fin_cases i <;> simp [rows, x, R] <;> field_simp <;> ring

theorem both : Nontrivial (H₁ t (s 1)) ∧ Nontrivial (H₁ t⁻¹ (s 1)⁻¹) := by
  have hs := s_ne 1
  simp only [s, pow_one] at hs ⊢
  exact ⟨forward t_ne hs, reciprocal t_ne hs⟩

end
end WildKnot.Pattern
