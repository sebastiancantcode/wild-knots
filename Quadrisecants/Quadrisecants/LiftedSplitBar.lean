import Quadrisecants.LiftedSplitMap

/-!
# The first three bar differentials

We orient two-cells by the presentation relation [gh] - [g] - ρ(g)[h].
This makes the relative degree-one quotient literally the module PG.
-/

namespace Quadrisecants.LiftedSplit.Bar
open Projective
noncomputable section

variable {G S R : Type*} [Group G] [Group S] [Ring R] (ρ : G →* R)

def d₁ : (G →₀ R) →ₗ[R] R := (boundary ρ).comp (relations ρ).mkQ

def d₂ : (G × G →₀ R) →ₗ[R] G →₀ R := Finsupp.linearCombination R (relation ρ)

def d₃ : (G × G × G →₀ R) →ₗ[R] G × G →₀ R :=
  Finsupp.linearCombination R fun ⟨g,h,k⟩ =>
    ρ g • Finsupp.single (h,k) 1 - Finsupp.single (g*h,k) 1 +
      Finsupp.single (g,h*k) 1 - Finsupp.single (g,h) 1

theorem range_d₂ : (d₂ ρ).range = relations ρ := Finsupp.range_linearCombination R

theorem zero_iff (x : G →₀ R) :
    (relations ρ).mkQ x = 0 ↔ ∃ y, d₂ ρ y = x := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← range_d₂]
  rfl

theorem d₁_d₂ (x : G × G →₀ R) : d₁ ρ (d₂ ρ x) = 0 := by
  rw [d₁, LinearMap.comp_apply, (zero_iff ρ _).mpr ⟨x,rfl⟩, map_zero]

theorem d₂_d₃ (x : G × G × G →₀ R) : d₂ ρ (d₃ ρ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single p a =>
    obtain ⟨g,h,k⟩ := p
    rw [d₃, Finsupp.linearCombination_single, map_smul]
    have h0 : d₂ ρ (ρ g • Finsupp.single (h,k) 1 - Finsupp.single (g*h,k) 1 +
        Finsupp.single (g,h*k) 1 - Finsupp.single (g,h) 1) = 0 := by
      simp only [d₂, map_add, map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
        relation, smul_sub, smul_add, map_mul, mul_smul, mul_assoc]
      abel
    rw [h0, smul_zero]

def edge (i : S →* G) : (S →₀ R) →ₗ[R] G →₀ R := Finsupp.lmapDomain R R i

def triangle (i : S →* G) : (S × S →₀ R) →ₗ[R] G × G →₀ R :=
  Finsupp.lmapDomain R R (Prod.map i i)

theorem d₂_triangle (i : S →* G) (x : S × S →₀ R) :
    d₂ ρ (triangle i x) = edge i (d₂ (ρ.comp i) x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single p a =>
    obtain ⟨s,t⟩ := p
    rw [triangle, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, d₂, d₂,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
    simp only [relation, Prod.map_apply, map_sub, map_add, map_smul, edge,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_mul, MonoidHom.comp_apply]

end
end Quadrisecants.LiftedSplit.Bar
