import Quadrisecants.Kernel
import Quadrisecants.Projective

/-!
# Local group images in the short proof, Sections 3 and 4

The hypotheses refer to crossed maps on the group before a choice of
free coordinates. The rank is taken over the augmentation field on the
universal module for the trivial action. In particular no rank bound on
the complementary projection is assumed.

For a half-open central strand, only detection of injectivity of finite
matrices by augmentation is needed. In the interior case we test the
boundary modulo coefficients supported at height zero. Both deductions
work over the original group algebra and its augmentation field.
-/

namespace Quadrisecants.LocalImage

noncomputable section

open Quadrisecants.Projective Quadrisecants.Rank

universe u v

variable {R k : Type*} [Ring R] [Field k]
variable {I G : Type u} {J : Type v} [Group G]

/-- The special case of detection by augmentation needed for an endpoint.
It only tests finite matrices over the original ring and its augmentation.
-/
def DetectsInjectivity (ε : R →+* k) : Prop :=
  ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (U : B → (A →₀ R) →ₗ[R] R), (equations ε (entries U)).ker = ⊥ →
      ∀ x : A →₀ R, (∀ j, U j x = 0) → x = 0

/-- Detection on finite matrices works for arbitrary families of equations
on a free module. Restrict to the support of the proposed solution, then
choose finitely many equations cutting out the augmented kernel there. -/
theorem zero_of_augmented_injective {ε : R →+* k}
    (hε : DetectsInjectivity.{u,v} ε) (U : J → (I →₀ R) →ₗ[R] R)
    (hU : (equations ε (entries U)).ker = ⊥)
    (x : I →₀ R) (hx : ∀ j, U j x = 0) : x = 0 := by
  classical
  let s := x.support
  let ext := Finsupp.lmapDomain R R (fun i : s => (i : I))
  have hr : ext.range = Finsupp.supported R R (s : Set I) := by
    rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported]
    congr 1
    ext i
    exact ⟨fun ⟨j, _, h⟩ => h ▸ j.property, fun hi => ⟨⟨i, hi⟩, trivial, rfl⟩⟩
  obtain ⟨y, hy⟩ : x ∈ ext.range := by
    rw [hr]
    exact (Finsupp.mem_supported R x).mpr (Finset.Subset.refl _)
  have zero : (equations ε (block (entries U) s)).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hz' : Finsupp.lmapDomain k k (fun i : s => (i : I)) z ∈
        (equations ε (entries U)).ker := by
      rw [LinearMap.mem_ker, equations_block]
      exact hz
    rw [hU, Submodule.mem_bot] at hz'
    rw [Submodule.mem_bot]
    apply Finsupp.mapDomain_injective (f := fun i : s => (i : I)) Subtype.val_injective
    rw [Finsupp.mapDomain_zero]
    exact hz'
  obtain ⟨t, ht⟩ := exists_finite_tests ε (block (entries U) s)
  let V := fun j : t => (U j).comp ext
  have hv : entries V = fun i (j : t) => block (entries U) s i j := by
    funext i j
    simp only [entries, V, LinearMap.comp_apply, ext, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, block]
  have hy0 : y = 0 := by
    apply hε V
    · rw [hv]
      exact ht.trans zero
    · intro j
      rw [show V j = (U j).comp ext from rfl, LinearMap.comp_apply, hy, hx]
  rw [← hy, hy0, map_zero]

variable {ρ : G →* R}

/-- The added projection equations do not enlarge the augmented kernel.
This binds the free-module rank estimate to the original characters. -/
theorem rank_adjoined {ε : R →+* k} (hε : ∀ g, ε (ρ g) = 1)
    (σ : PG ρ →ₗ[R] (G →₀ R)) (f : J → G → R) (hf : ∀ j, Crossed ρ (f j))
    (n : J → R) {r : ℕ}
    (hr : Module.rank k (LinearMap.pi (fun j => augmentedForm ε hε (hf j))).ker ≤ r) :
    Module.rank k (equations ε (entries (adjoinedForms σ f hf n))).ker ≤ r :=
  augmented_kernel_of_projection ε (adjoinedForms σ f hf n)
    (relations (1 : G →* k)).mkQ (augmentedSection ε hε σ)
    (fun j => augmentedForm ε hε (hf j))
    (adjoinedForms_inl ε hε σ f hf n) (adjoinedForms_inr ε hε σ f hf n) hr

/-- The endpoint conclusion. The coefficient-ring image of every member
of A is trivial. With the canonical inclusion of a group into a group
algebra this is precisely triviality of its local image. -/
theorem trivial_of_rank_zero {ε : R →+* k} (hε : ∀ g, ε (ρ g) = 1)
    (hdet : DetectsInjectivity.{u,max u v} ε) (hlift : LiftsModuloPrincipal ρ)
    (A : Subgroup G) (f : J → G → R) (hf : ∀ j, Crossed ρ (f j))
    (hA : ∀ j, ∃ n : R, ∀ a ∈ A, f j a = principal ρ n a)
    (hr : Module.rank k (LinearMap.pi (fun j => augmentedForm ε hε (hf j))).ker = 0) :
    ∀ a ∈ A, ρ a = 1 := by
  choose n hn using hA
  obtain ⟨σ, hσ⟩ := exists_section hlift
  have h := rank_adjoined hε σ f hf n (r := 0) (by simp only [hr, Nat.cast_zero, le_refl])
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Submodule.rank_eq_zero] at h
  intro a ha
  have he := zero_of_augmented_injective hdet _ h (σ (d ρ a))
    (adjoinedForms_vanish hσ f hf n a (fun j => hn j a ha))
  apply sub_eq_zero.mp
  rw [← freeBoundary_section hσ a, he, map_zero]

variable {H F : Type*} [Group H] [AddCommGroup F] [Module R F]

/-- The cyclicity deduction on any ambient module. The additional test is
the boundary modulo an additive subgroup S. In the application S is the
group algebra supported on the kernel of the height. -/
theorem height_injective (A : Subgroup G) (φ : G →* H)
    (ι : H →* R) (hi : Function.Injective ι)
    (height : H → ℤ) (hdiv : ∀ p q, height (p / q) = height p - height q)
    (S : AddSubgroup R) (hS : ∀ p, height p = 0 → ι p ∈ S)
    (z : G → F) (b : F →ₗ[R] R) (hb : ∀ g, b (z g) = ι (φ g) - 1)
    (U : J → F →ₗ[R] R) (hA : ∀ a ∈ A, ∀ j, U j (z a) = 0)
    (hdet : ∀ x, (∀ j, U j x = 0) → b x ∈ S → x = 0) :
    Set.InjOn height (A.map φ : Set H) := by
  have h1 : (1 : R) ∈ S := by
    rw [← map_one ι]
    apply hS
    simpa only [div_eq_mul_inv, mul_inv_cancel, sub_self] using hdiv 1 1
  have hz (a : G) (ha : a ∈ A) (h : height (φ a) = 0) : φ a = 1 := by
    have hs : b (z a) ∈ S := by
      rw [hb]
      exact S.sub_mem (hS _ h) h1
    have he := hdet _ (hA a ha) hs
    apply hi
    rw [map_one]
    apply sub_eq_zero.mp
    rw [← hb, he, map_zero]
  intro p hp q hq heq
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hp
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hq
  have h := hz (a / c) (A.div_mem ha hc) (by rw [map_div, hdiv, heq, sub_self])
  rw [map_div] at h
  exact div_eq_one.mp h

/-- The same result starting with a family of crossed maps principal on A.
The remaining detection hypothesis applies to the actual equations on
the free module, with the complementary coordinates adjoined. -/
theorem height_injective_of_lifts (A : Subgroup G) (φ : G →* H)
    (ι : H →* R) (hi : Function.Injective ι)
    (height : H → ℤ) (hdiv : ∀ p q, height (p / q) = height p - height q)
    (S : AddSubgroup R) (hS : ∀ p, height p = 0 → ι p ∈ S)
    (hlift : LiftsModuloPrincipal (ι.comp φ))
    (f : J → G → R) (hf : ∀ j, Crossed (ι.comp φ) (f j))
    (hA : ∀ j, ∃ n : R, ∀ a ∈ A, f j a = principal (ι.comp φ) n a)
    (hdet : ∀ σ : PG (ι.comp φ) →ₗ[R] (G →₀ R),
      (relations (ι.comp φ)).mkQ.comp σ = LinearMap.id →
      ∀ n : J → R, ∀ x, (∀ j, adjoinedForms σ f hf n j x = 0) →
        freeBoundary (ι.comp φ) x ∈ S → x = 0) :
    Set.InjOn height (A.map φ : Set H) := by
  choose n hn using hA
  obtain ⟨σ, hσ⟩ := exists_section hlift
  exact height_injective A φ ι hi height hdiv S hS (fun g => σ (d (ι.comp φ) g))
    (freeBoundary (ι.comp φ)) (freeBoundary_section hσ)
    (adjoinedForms σ f hf n)
    (fun a ha => adjoinedForms_vanish hσ f hf n a (fun j => hn j a ha))
    (hdet σ hσ n)

/-- A concrete model for the additive subgroup of the group algebra with
coefficients supported in height zero. -/
def heightZero (k : Type*) [Field k] (height : H → ℤ) :
    AddSubgroup (MonoidAlgebra k H) where
  carrier := {x | ∀ p, height p ≠ 0 → x.coeff p = 0}
  zero_mem' := by intro p _; simp
  add_mem' := by
    intro x y hx hy p hp
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hx p hp, hy p hp, add_zero]
  neg_mem' := by
    intro x hx p hp
    simp only [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, hx p hp, neg_zero]

theorem of_mem_heightZero (k : Type*) [Field k] (height : H → ℤ) (p : H)
    (hp : height p = 0) : MonoidAlgebra.of k H p ∈ heightZero k height := by
  classical
  intro q hq
  have hne : p ≠ q := by
    rintro rfl
    exact hq hp
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

end

end Quadrisecants.LocalImage
