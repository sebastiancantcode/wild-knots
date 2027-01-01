import Quadrisecants.IndicateSpine

/-! Square boundaries in iterated covers. A cover replaces each edge and
square by a copy at every deck index. The translated boundary is exactly
the twisted boundary after gathering coefficients by their underlying
edge. Injectivity survives both this operation and arbitrary restrictions. -/
namespace Quadrisecants.Indicate
open Finsupp LiftedSplit.Chains SupportDrop Rank
noncomputable section

/-- Two length-two paths with the same endpoints. The four edge names
are listed in traversal order along the two paths. -/
structure Squares where
  E : Type
  F : Type
  a : F → E
  b : F → E
  c : F → E
  d : F → E

namespace Squares
variable (S : Squares)

def boundary : (S.F →₀ ℚ) →ₗ[ℚ] S.E →₀ ℚ :=
  linearCombination ℚ fun f =>
    (single (S.a f) 1 - single (S.d f) 1) - (single (S.c f) 1 - single (S.b f) 1)

def Independent : Prop := Function.Injective S.boundary

abbrev restrict {I : Type} (i : I ↪ S.F) : Squares where
  E := S.E
  F := I
  a := S.a ∘ i
  b := S.b ∘ i
  c := S.c ∘ i
  d := S.d ∘ i

variable {S} in
theorem Independent.restrict (h : S.Independent) {I : Type} (i : I ↪ S.F) :
    (S.restrict i).Independent := by
  have eq : (S.restrict i).boundary = S.boundary.comp (lmapDomain ℚ ℚ i) := by
    apply lhom_ext
    intro f r
    rw [LinearMap.comp_apply,lmapDomain_apply,mapDomain_single,boundary,boundary,
      linearCombination_single,linearCombination_single]
    rfl
  unfold Independent
  rw [eq]
  intro x y e
  exact mapDomain_injective i.injective (h e)

variable {Γ : Type} [Group Γ] (τ : S.E → Γ)
local notation "Λ" => MonoidAlgebra ℚ Γ
local notation "ι" => (MonoidAlgebra.of ℚ Γ)

abbrev cover : Squares where
  E := S.E × Γ
  F := S.F × Γ
  a f := (S.a f.1,f.2)
  b f := (S.b f.1,f.2 * τ (S.a f.1))
  c f := (S.c f.1,f.2)
  d f := (S.d f.1,f.2 * τ (S.c f.1))

def twist : (S.F →₀ Λ) →ₗ[Λ] S.E →₀ Λ :=
  linearCombination Λ fun f =>
    (single (S.a f) 1 - single (S.d f) (ι (τ (S.c f)))) -
      (single (S.c f) 1 - single (S.b f) (ι (τ (S.a f))))

theorem ordinary_twist : ordinary (S.twist τ) = S.boundary := by
  classical
  apply lhom_ext
  intro f r
  rw [ordinary,reduce,linearCombination_single,twist,linearCombination_single,one_smul,
    boundary,linearCombination_single]
  apply congrArg (r • ·)
  ext b
  change augmentation (k := ℚ) (P := Γ) _ = _
  simp only [Finsupp.sub_apply,map_sub,Finsupp.single_apply,
    apply_ite (augmentation (k := ℚ) (P := Γ)),map_one,map_zero]
  simp only [augmentation,MonoidAlgebra.lift_of,MonoidHom.one_apply]

def gather (I Γ : Type) [Group Γ] :
    (I × Γ →₀ ℚ) ≃ₗ[ℚ] I →₀ MonoidAlgebra ℚ Γ :=
  (curryLinearEquiv ℚ).trans (mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ).symm)

theorem gather_single {I : Type} (i : I) (g : Γ) :
    gather I Γ (single (i,g) 1) = single i (ι g) := by
  change mapRange (MonoidAlgebra.coeffLinearEquiv ℚ).symm (map_zero _)
    (single (i,g) (1:ℚ)).curry = _
  rw [curry_single,mapRange_single]
  rfl

theorem cover_boundary (v : S.F × Γ →₀ ℚ) :
    gather S.E Γ ((S.cover τ).boundary v) = S.twist τ (gather S.F Γ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single f r =>
    obtain ⟨f,g⟩ := f
    rw [show single (f,g) r = r • (single (f,g) 1 : S.F × Γ →₀ ℚ) by
          rw [smul_single,smul_eq_mul,mul_one],
      map_smul (S.cover τ).boundary,map_smul (gather S.E Γ),map_smul (gather S.F Γ),
      LinearMap.map_smul_of_tower]
    apply congrArg (r • ·)
    rw [boundary,linearCombination_single,one_smul]
    simp only [cover,map_sub,gather_single,twist,linearCombination_single,smul_sub,smul_single,
      smul_eq_mul,mul_one,map_mul]

variable {S τ} in
theorem Independent.cover (h : S.Independent) (ind : LocallyIndicable Γ) (τ : S.E → Γ) :
    (S.cover τ).Independent := by
  have inj := two_dimensional ind (S.twist τ) (by rw [ordinary_twist]; exact h)
  intro x y e
  apply (gather S.F Γ).injective
  apply inj
  rw [← cover_boundary,← cover_boundary]
  exact congrArg _ e

variable {S} in
theorem Independent.cyclic (h : S.Independent) (τ : S.E → Multiplicative ℤ) :
    (S.cover τ).Independent := h.cover cyclic_indicable τ

end Squares
end
end Quadrisecants.Indicate
