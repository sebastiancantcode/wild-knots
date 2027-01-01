import Quadrisecants.TrivialAction
import Quadrisecants.TailEvaluation

/-!
# Rationalizing the integral evaluation classes

A nonzero integral multiple of any vector for the trivial action
is represented by one group element. Thus it suffices to detect
vanishing on the abelianization before extending scalars.
-/

namespace Quadrisecants.Projective
open TailEvaluation TrivialAction

variable {G : Type*} [Group G] {P : Set ℝ}
local notation "ρ" => (1 : G →* ℚ)

private theorem d_zpow (g : G) (n : ℤ) : d ρ (g ^ n) = (n : ℚ) • d ρ g := by
  rw [Int.cast_smul_eq_zsmul]
  exact congrArg Multiplicative.toAdd (map_zpow (dHom ℚ G) g n)

/-- Clear all denominators and combine the resulting integral powers. -/
theorem rational_multiple (v : PG ρ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ g : G, (n : ℚ) • v = d ρ g := by
  obtain ⟨f, rfl⟩ := (relations ρ).mkQ_surjective v
  induction f using Finsupp.induction_linear with
  | zero =>
    refine ⟨1, one_ne_zero, 1, ?_⟩
    rw [map_zero, smul_zero]
    exact (congrArg Multiplicative.toAdd (map_one (dHom ℚ G))).symm
  | single g r =>
    have t : Finsupp.single g r = r • (Finsupp.single g 1 : G →₀ ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine ⟨r.den, r.den_nz, g ^ r.num, ?_⟩
    rw [t, map_smul, ← mul_smul, Rat.den_mul_eq_num, d_zpow]
    rfl
  | add x y hx hy =>
    obtain ⟨m, hm, g, hg⟩ := hx
    obtain ⟨n, hn, h, hh⟩ := hy
    refine ⟨m * n, mul_ne_zero hm hn, g ^ (n : ℤ) * h ^ (m : ℤ), ?_⟩
    rw [map_add, smul_add, crossed_d, MonoidHom.one_apply, one_smul, d_zpow, d_zpow,
      Int.cast_natCast, Int.cast_natCast, ← hg, ← hh, ← mul_smul, ← mul_smul,
      Nat.cast_mul, mul_comm (n : ℚ)]

private theorem detect (E : G → ↥P → ℤ)
    (inj : ∀ g, (∃ c : ℤ, ∀ a, E g a = c) → Group.Abelianization.of g = 1)
    (D : PG ρ →ₗ[ℚ] (↥P → ℚ)) (rep : ∀ g, ∃ c : ℚ, ∀ a, D (d ρ g) a = (E g a : ℚ) + c)
    (a : P) : Function.Injective ((normalize a).comp D) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨n, hn, g, hg⟩ := rational_multiple v
  have he : (normalize a).comp D (d ρ g) = 0 := by
    rw [← hg, map_smul, hv, smul_zero]
  obtain ⟨c, hc⟩ := rep g
  have zero : Group.Abelianization.of g = 1 := by
    refine inj g ⟨E g a, fun b => ?_⟩
    have eq := congrFun he b
    rw [LinearMap.comp_apply, TailEvaluation.normalize_apply, hc, hc,
      add_sub_add_right_eq_sub, Pi.zero_apply] at eq
    exact Rat.intCast_injective (sub_eq_zero.mp eq)
  have dg : d ρ g = 0 := by
    rw [← abelianD_of ℚ G, zero, ofMul_one, map_zero]
  exact (smul_eq_zero.mp (hg.trans dg)).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- The integral evaluations give a rational linear map whose normalization
at any exterior parameter detects every rational homology class. -/
theorem rationalization (E : G → ↥P → ℤ)
    (add : ∀ g h, ∃ c : ℤ, ∀ a, E (g * h) a = E g a + E h a + c)
    (inj : ∀ g, (∃ c : ℤ, ∀ a, E g a = c) → Group.Abelianization.of g = 1) :
    ∃ D : PG ρ →ₗ[ℚ] (↥P → ℚ), (∀ a : P, Function.Injective ((normalize a).comp D)) ∧
      ∀ g, ∃ c : ℚ, ∀ a, D (d ρ g) a = (E g a : ℚ) + c := by
  by_cases ne : Nonempty ↥P
  · obtain ⟨a⟩ := ne
    let F (g : G) (q : P) := (E g q : ℚ) - (E g a : ℚ)
    have hF : Crossed ρ F := by
      intro g h
      obtain ⟨c, hc⟩ := add g h
      rw [MonoidHom.one_apply, one_smul]
      funext q
      simp only [F, Pi.add_apply, hc, Int.cast_add, add_sub_add_right_eq_sub, add_sub_add_comm]
    have rep (g : G) : ∃ c : ℚ, ∀ q, desc F hF (d ρ g) q = (E g q : ℚ) + c := by
      refine ⟨-(E g a : ℚ), fun q => ?_⟩
      rw [desc_d]
      exact sub_eq_add_neg _ _
    exact ⟨desc F hF, detect E inj _ rep, rep⟩
  · exact ⟨0, fun a => (ne ⟨a⟩).elim, fun _ => ⟨0, fun a => (ne ⟨a⟩).elim⟩⟩

end Quadrisecants.Projective
