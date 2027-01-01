import Quadrisecants.TailEvaluation

/-!
# Common kernels of the tail tests

The evaluation model may be just an embedding. The testing family
may also have additional members, or use different signs. Only
simultaneous vanishing is used in either rank bound.
-/

namespace Quadrisecants.TailEvaluation
open Set
noncomputable section

variable {P : Set ℝ} {p : ℝ} {a b : P} {k V J : Type*}
  [Field k] [AddCommGroup V] [Module k V]
  (D : V →ₗ[k] (↥P → k)) (F : J → V →ₗ[k] k)

theorem injective_normalize (inj : Function.Injective D) (h : ∀ v, D v a = 0) :
    Function.Injective ((normalize a).comp D) := by
  intro x y he
  apply inj
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, normalize_fixed _ (h x),
    normalize_fixed _ (h y)] at he

private theorem vanishes (v : (LinearMap.pi F).ker) (j : J) : F j v.val = 0 :=
  congrFun (LinearMap.mem_ker.mp v.property) j

/-- Restriction of the endpoint difference to the simultaneous kernel
is injective. This also applies when P has infinitely many components. -/
theorem rank_le_one (hp : p ∉ P) (inj : Function.Injective ((normalize a).comp D))
    (detect : ∀ v, (∀ j, F j v = 0) → ∀ q, test p a b q (D v) = 0) :
    Module.rank k (LinearMap.pi F).ker ≤ 1 := by
  let E := (normalize a).comp D
  let K := (LinearMap.pi F).ker
  let eval : (↥P → k) →ₗ[k] k := LinearMap.proj b
  let L : K →ₗ[k] k := eval.comp (E.comp K.subtype)
  have form (v : K) : E v.val = L v • ⇑(step k hp) :=
    normalize_of_vanish hp (D v.val) (detect _ (vanishes F v))
  have h : Function.Injective L := by
    intro u v e
    apply Subtype.ext
    apply inj
    change E u.val = E v.val
    rw [form u, form v, e]
  simpa only [Module.rank_self, Cardinal.lift_one, Cardinal.lift_le_one_iff] using
    L.lift_rank_le_of_injective h

/-- At a left endpoint all outside parameters are on the right. A class
in the kernel has the same value at every point of P as at b. -/
theorem endpoint_rank_zero (right : ∀ q : P, p < q.val)
    (inj : Function.Injective ((normalize b).comp D))
    (detect : ∀ v, (∀ j, F j v = 0) → ∀ q : P, p < q.val → D v q - D v b = 0) :
    Module.rank k (LinearMap.pi F).ker = 0 := by
  rw [Submodule.rank_eq_zero]
  refine eq_bot_iff.mpr fun v hv => ?_
  rw [Submodule.mem_bot]
  apply inj
  rw [map_zero]
  exact (endpoint_iff right (D v)).mp (detect v (vanishes F ⟨v, hv⟩))

end
end Quadrisecants.TailEvaluation
