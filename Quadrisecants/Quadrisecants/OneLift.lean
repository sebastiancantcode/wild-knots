import Quadrisecants.Projective
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# A single lifting problem detects projectivity

It suffices to lift the universal displacement to the free module
on the group. A change of base origin is harmless.
-/

namespace Quadrisecants.Projective

noncomputable section
variable {R G M E N : Type*} [Ring R] [Group G]
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup E] [Module R E] [Module ℚ E]
  [AddCommGroup N] [Module R N] [Module ℚ N]

def linearAction (M : Type*) [AddCommGroup M] [Module R M] [Module ℚ M] (r : R) :
    M →ₗ[ℚ] M := (smulAddHom R M r).toRatLinearMap

theorem linearAction_apply (r : R) (x : M) : linearAction M r x = r • x := rfl

def rationalMap (q : E →ₗ[R] N) : E →ₗ[ℚ] N := q.toAddMonoidHom.toRatLinearMap

theorem rationalMap_apply (q : E →ₗ[R] N) (x : E) : rationalMap q x = q x := rfl

variable {ρ : G →* R}

theorem one_section (z : G → G →₀ R) (hz : Crossed ρ z)
    (h : ∀ g, (relations ρ).mkQ (z g) = d ρ g) :
    ∃ s : PG ρ →ₗ[R] (G →₀ R), (relations ρ).mkQ.comp s = LinearMap.id :=
  ⟨desc z hz, hom_ext fun g => by rw [LinearMap.comp_apply, desc_d, h, LinearMap.id_apply]⟩

theorem one_lift (z : G → G →₀ R) (hz : Crossed ρ z)
    (h : ∀ g, (relations ρ).mkQ (z g) = d ρ g) :
    Module.Projective R (PG ρ) := by
  obtain ⟨s,hs⟩ := one_section z hz h
  exact Module.Projective.of_split s _ hs

theorem one_lift_iff (ρ : G →* R) :
    Module.Projective R (PG ρ) ↔
      ∃ z : G → G →₀ R, Crossed ρ z ∧ ∃ n : PG ρ,
        ∀ g, (relations ρ).mkQ (z g) = d ρ g + principal ρ n g := by
  constructor
  · intro hp
    obtain ⟨s,hs⟩ := exists_section ((projective_iff_lifts ρ).mp hp)
    refine ⟨_,(crossed_d ρ).map s,0,fun g => ?_⟩
    rw [principal, smul_zero, add_zero]
    exact DFunLike.congr_fun hs (d ρ g)
  · rintro ⟨z,hz,n,hn⟩
    obtain ⟨w,hw,h⟩ := correct_principal (relations ρ).mkQ (relations ρ).mkQ_surjective hz n hn
    exact one_lift w hw h

end
end Quadrisecants.Projective
