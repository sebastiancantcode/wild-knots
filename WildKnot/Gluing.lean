module

public import WildKnot.Completion
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Gluing and rigidity

Consequences of the two Mayer–Vietoris segments in Sections 4 and 5.
The exactness and the small-error estimate are explicit hypotheses.
-/

open Module Filter Topology

namespace WildKnot

section Exact

variable {k V W J X : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup J] [Module k J]
  [AddCommGroup X] [Module k X]

/-- Eliminate the inner summand from the cokernel if the inner boundary map is onto. -/
theorem exterior_quotient (j : V →ₗ[k] W) (i : V →ₗ[k] J) (q : W × J →ₗ[k] X)
    (hi : Function.Surjective i) (hex : Function.Exact (j.prod i) q)
    (hq : Function.Surjective q) :
    Nonempty ((W ⧸ (LinearMap.ker i).map j) ≃ₗ[k] X) := by
  let f := q.comp (LinearMap.inl k W J)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨⟨w,y⟩, rfl⟩ := hq x
    obtain ⟨v, rfl⟩ := hi y
    refine ⟨w - j v, ?_⟩
    change q (w - j v, 0) = q (w, i v)
    rw [show (w - j v, (0 : J)) = (w,i v) - (j.prod i) v by ext <;> simp,
      map_sub, hex.apply_apply_eq_zero, sub_zero]
  have ker : LinearMap.ker f = (LinearMap.ker i).map j := by
    ext w
    change q (w,0) = 0 ↔ ∃ v, i v = 0 ∧ j v = w
    rw [hex (w,0)]
    simp only [Set.mem_range, LinearMap.prod_apply, Function.prod, Prod.mk.injEq, and_comm]
  rw [← ker]
  exact ⟨f.quotKerEquivOfSurjective sur⟩

/-- Changing a compact exterior has a cost independent of the size of the interior.
Finiteness of the interior is a consequence of the hypotheses. -/
theorem gluing_bounds [Module.Finite k V] [Module.Finite k W] [Module.Finite k X]
    (f : V →ₗ[k] W × J) (q : W × J →ₗ[k] X)
    (hex : Function.Exact f q) (hq : Function.Surjective q) :
    Module.Finite k J ∧ finrank k J ≤ finrank k X + finrank k V ∧
    finrank k X ≤ finrank k J + finrank k W := by
  let : Module.Finite k (W × J) := Module.Finite.of_exact hex hq
  let : Module.Finite k J := Module.Finite.of_surjective (LinearMap.snd k W J)
    (fun y => ⟨(0, y), rfl⟩)
  have hd := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, hex.linearMap_ker_eq, finrank_prod] at hd
  have hv := f.finrank_range_le
  exact ⟨inferInstance, by omega, by omega⟩

/-- An injective family of independent block classes yields a lower bound. -/
theorem block_lower_bound [Module.Finite k X] (n : ℕ) (f : (Fin n → k) →ₗ[k] X)
    (hf : Function.Injective f) : n ≤ finrank k X := by
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end Exact

/-- A coordinate error of arbitrarily high order forces constancy on a connected
parameter set. Every exponent is treated separately, so no uniform neighborhood
for the infinitely many coefficients is assumed. -/
theorem rigid {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (f : T → Coeff)
    (approx : ∀ x : T, ∀ N : ℤ, ∀ᶠ y in 𝓝 x,
      f y - f x ≠ 0 → (N : ℝ) - 3/8 ≤ ((f y - f x).order : ℝ))
    (x y : T) : f x = f y := by
  apply HahnSeries.ext
  funext n
  have hl : IsLocallyConstant (fun z => (f z).coeff n) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    filter_upwards [approx z (n + 1)] with w hw
    by_cases he : f w - f z = 0
    · rw [sub_eq_zero.mp he]
    have hlt : n < (f w - f z).order := by
      have hv := hw he
      push_cast at hv
      have : (n : ℝ) < ((f w - f z).order : ℝ) := by linarith
      exact_mod_cast this
    exact sub_eq_zero.mp (HahnSeries.coeff_sub.symm.trans
      (HahnSeries.coeff_eq_zero_of_lt_order hlt))
  exact hl.apply_eq_of_preconnectedSpace x y

abbrev Vec (n : ℕ) := Fin n → Coeff

/-- Local data predicted by the handlebody construction for one index and axis.
The linear map `proj` plays the role of the boundary projection. -/
structure BoundaryChart {T : Type*} [TopologicalSpace T] (n : T → ℕ) (x : T) where
  patch : Set T
  near : patch ∈ 𝓝 x
  connected : IsPreconnected patch
  dim : ℕ
  exterior : ℕ
  j : Vec dim →ₗ[Coeff] Vec exterior
  proj : patch → Vec dim →ₗ[Coeff] Vec dim
  rank : ∀ y : patch, n y.val =
    finrank Coeff (Vec exterior ⧸ (LinearMap.ker (proj y)).map j)
  approx : ∀ y : patch, ∀ v i, ∀ N : ℤ, ∀ᶠ z in 𝓝 y,
    proj z v i - proj y v i ≠ 0 →
      (N : ℝ) - 3/8 ≤ ((proj z v i - proj y v i).order : ℝ)

theorem BoundaryChart.fixed {T : Type*} [TopologicalSpace T] {n : T → ℕ} {x : T}
    (C : BoundaryChart n x) : ∀ᶠ y in 𝓝 x, n y = n x := by
  let : PreconnectedSpace C.patch := isPreconnected_iff_preconnectedSpace.mp C.connected
  let x' : C.patch := ⟨x, mem_of_mem_nhds C.near⟩
  filter_upwards [C.near] with y hy
  let y' : C.patch := ⟨y, hy⟩
  have hp : C.proj y' = C.proj x' := by
    apply LinearMap.ext
    intro v
    funext i
    exact rigid (fun a => C.proj a v i) (fun a => C.approx a v i) y' x'
  change n y'.val = n x'.val
  rw [C.rank y', C.rank x', hp]

end WildKnot
