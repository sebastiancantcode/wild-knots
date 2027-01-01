import Quadrisecants.LocalImage
import Quadrisecants.LaurentMatrix

/-! The linking class provides the distinguished nonzero vector in the
augmented kernel. The rank bound is used over the coefficient field only. -/

namespace Quadrisecants.LocalImage
open Projective Rank LaurentMatrix

variable {R k G I J : Type*} [Ring R] [Field k] [Group G]

theorem spans_kernel (ε : R →+* k) (U : J → (I →₀ R) →ₗ[R] R)
    (X : I →₀ R) (hX : ∀ j, U j X = 0) (hn : ∃ i, ε (X i) ≠ 0)
    (hr : Module.rank k (equations ε (entries U)).ker ≤ 1)
    (y : I →₀ k) (hy : equations ε (entries U) y = 0) :
    ∃ c : k, ∀ i, y i = c * ε (X i) := by
  obtain ⟨j,hj⟩ := hn
  refine ⟨y j * (ε (X j))⁻¹,fun i => ?_⟩
  have eq := rank_one_submodule_relation _ hr (Finsupp.lapply j) (Finsupp.lapply i)
    _ y (mapRange_mem_ker ε U X hX) (LinearMap.mem_ker.mpr hy)
    (by simpa only [Finsupp.lapply_apply,Finsupp.mapRange_apply] using hj)
  simpa only [Finsupp.lapply_apply,Finsupp.mapRange_apply] using eq

theorem adjoined_line {ρ : G →* R} {ε : R →+* k} (hε : ∀ g, ε (ρ g) = 1)
    {σ : PG ρ →ₗ[R] (G →₀ R)} (hs : (relations ρ).mkQ.comp σ = LinearMap.id)
    (f : J → G → R) (hf : ∀ j, Crossed ρ (f j)) (n : J → R)
    (a : G) (ha : ∀ j, f j a = principal ρ (n j) a)
    (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h) (hne : χ a ≠ 0)
    (hr : Module.rank k (LinearMap.pi (fun j => augmentedForm ε hε (hf j))).ker ≤ 1)
    (y : G →₀ k) (hy : equations ε (entries (adjoinedForms σ f hf n)) y = 0) :
    ∃ c : k, ∀ i, y i = c * ε (σ (d ρ a) i) := by
  have hr' := rank_adjoined hε σ f hf n (r := 1) (by simpa only [Nat.cast_one] using hr)
  rw [Nat.cast_one] at hr'
  exact spans_kernel ε _ _ (adjoinedForms_vanish hs f hf n a ha)
    (exists_nonzero_coordinate hs ε hε χ hχ hne) hr' y hy

variable {H : Type*} [Group H]

theorem unit_height_boundary (l : H →* Multiplicative ℤ) (φ : G →* H)
    {σ : PG ((MonoidAlgebra.of k H).comp φ) →ₗ[MonoidAlgebra k H] (G →₀ MonoidAlgebra k H)}
    (hs : (relations ((MonoidAlgebra.of k H).comp φ)).mkQ.comp σ = LinearMap.id)
    (a : G) (ha : (l (φ a)).toAdd = 1) :
    byHeight k l (freeBoundary ((MonoidAlgebra.of k H).comp φ)
      (σ (d ((MonoidAlgebra.of k H).comp φ) a))) = LaurentPolynomial.T 1 - 1 := by
  rw [freeBoundary_section hs, map_sub, map_one, MonoidHom.comp_apply,
    MonoidAlgebra.of_apply, byHeight_single, ha]
  rfl

end Quadrisecants.LocalImage
