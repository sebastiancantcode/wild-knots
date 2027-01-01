import Mathlib.LinearAlgebra.Prod

/-! Restrict an equivariant period to the first summand of a two-set
Mayer–Vietoris splitting. The scalar semiring can in particular be ℚ. -/

namespace Quadrisecants.PeriodLift

section Linear

variable {R G S I J E M : Type*} [Semiring R]
  [AddCommMonoid S] [AddCommMonoid I] [AddCommMonoid J]
  [AddCommMonoid E] [AddCommMonoid M]
  [Module R S] [Module R I] [Module R J] [Module R E] [Module R M]

/-- Agreement on all classes lying over the first summand determines the map. -/
theorem unique {res : S →ₗ[R] I × J} (hs : Function.Surjective res)
    {α : S →ₗ[R] E} {β γ : I →ₗ[R] E}
    (hβ : ∀ x s, res s = (x, 0) → β x = α s)
    (hγ : ∀ x s, res s = (x, 0) → γ x = α s) : β = γ := by
  apply LinearMap.ext
  intro x
  obtain ⟨s, h⟩ := hs (x, 0)
  exact (hβ x s h).trans (hγ x s h).symm

variable [SMul G S] [SMul G I] [SMulZeroClass G J] [SMul G E]

/-- The lift is unique with the prescribed periods. Neither a splitting
of the coefficient map nor an action on its codomain is required. -/
theorem lift (res : S →ₗ[R] I × J) (hr : Function.Bijective res)
    (q : E →ₗ[R] M) (D : I →ₗ[R] M) (α : S →ₗ[R] E)
    (er : ∀ (g : G) s, res (g • s) = g • res s)
    (ea : ∀ (g : G) s, α (g • s) = g • α s)
    (h : q.comp α = D.comp ((LinearMap.fst R I J).comp res)) :
    ∃! β : I →ₗ[R] E, (∀ (g : G) x, β (g • x) = g • β x) ∧ q.comp β = D ∧
      ∀ x s, res s = (x, 0) → β x = α s := by
  let j := (LinearEquiv.ofBijective res hr).symm.toLinearMap.comp (LinearMap.inl R I J)
  have hj (x : I) : res (j x) = (x, 0) :=
    LinearEquiv.apply_ofBijective_symm_apply res (h := hr) (x, 0)
  have rule (x : I) (s : S) (hs : res s = (x, 0)) : (α.comp j) x = α s :=
    congrArg α (hr.injective ((hj x).trans hs.symm))
  refine ⟨α.comp j, ⟨?_, ?_, rule⟩, fun _ hβ => unique hr.surjective hβ.2.2 rule⟩
  · intro g x
    have eq : res (g • j x) = (g • x, 0) := by
      rw [er, hj]
      exact Prod.ext rfl (smul_zero g)
    exact (rule _ _ eq).trans (ea g (j x))
  · apply LinearMap.ext
    intro x
    have eq := LinearMap.congr_fun h (j x)
    simpa only [LinearMap.comp_apply, hj, LinearMap.fst_apply] using eq

end Linear

section Translations

variable {X C G E : Type*} [AddCommGroup E]

/-- On one path component, two additive transports with the same periods
on based loops differ by endpoint translations. The translation is unique
after it is normalized at the basepoint. -/
theorem same_periods {P : X → X → Type*}
    (comp : ∀ {x y z}, P x y → P y z → P x z) (o : X)
    (out : ∀ x, P o x) (back : ∀ x, P x o)
    (T U : ∀ {x y}, P x y → E)
    (hT : ∀ ⦃x y z⦄ (p : P x y) (q : P y z), T (comp p q) = T p + T q)
    (hU : ∀ ⦃x y z⦄ (p : P x y) (q : P y z), U (comp p q) = U p + U q)
    (same : ∀ p : P o o, U p = T p) :
    ∃! c : X → E, c o = 0 ∧ ∀ ⦃x y⦄ (p : P x y), U p - T p = c y - c x := by
  let δ {x y} (p : P x y) := U p - T p
  have add {x y z} (p : P x y) (q : P y z) : δ (comp p q) = δ p + δ q := by
    simp only [δ, hT, hU, add_sub_add_comm]
  have zero (p : P o o) : δ p = 0 := sub_eq_zero.mpr (same p)
  refine ⟨fun x => δ (out x), ⟨zero _, ?_⟩, ?_⟩
  · intro x y p
    have he := (zero (comp (comp (out x) p) (back y))).trans
      (zero (comp (out y) (back y))).symm
    rw [add, add, add] at he
    exact eq_sub_iff_add_eq'.mpr (add_right_cancel he)
  · intro c hc
    funext x
    have hx := hc.2 (out x)
    rw [hc.1, sub_zero] at hx
    exact hx.symm

variable [SMul G X] [SMul G C] [DistribSMul G E]

/-- Two primitives of the same increments on each component determine
affine actions conjugate by one translation per component. -/
theorem change_basepoint (π : X → C) (hs : Function.Surjective π)
    (he : ∀ (g : G) x, π (g • x) = g • π x)
    (a b : X → E) (d d' : G → C → E)
    (hab : ∀ x y, π x = π y → b x - b y = a x - a y)
    (ha : ∀ g x, a (g • x) = g • a x + d g (π x))
    (hb : ∀ g x, b (g • x) = g • b x + d' g (π x)) :
    ∃ t : C → E, (∀ x, b x = a x + t (π x)) ∧
      ∀ g i v, g • (v + t i) + d' g i = (g • v + d g i) + t (g • i) := by
  obtain ⟨s, h⟩ := hs.hasRightInverse
  let t (i : C) := b (s i) - a (s i)
  have ht (x : X) : b x = a x + t (π x) := by
    have eq := sub_eq_zero.mpr (hab x (s (π x)) (h _).symm)
    rw [sub_sub_sub_comm] at eq
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp eq)
  refine ⟨t, ht, ?_⟩
  intro g i v
  obtain ⟨x, rfl⟩ := hs i
  have eq := ht (g • x)
  rw [hb, ha, he, ht x, smul_add, add_assoc, add_assoc] at eq
  rw [smul_add, add_assoc, add_assoc, add_left_cancel eq]

end Translations
end Quadrisecants.PeriodLift
