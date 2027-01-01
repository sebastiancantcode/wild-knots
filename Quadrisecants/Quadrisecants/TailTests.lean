import Quadrisecants.TailEvaluationRank

/-! Each exterior point except the endpoint on its side gives one
test. A single index type handles interior and one-sided cuts. -/

namespace Quadrisecants.TailEvaluation
open Set
noncomputable section

variable {P : Set ℝ} {p : ℝ} {a b : P} {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev Tails (p : ℝ) (a b : P) := {q : P // q ≠ if p < q.val then b else a}

def periods (p : ℝ) (a b : P) (D : V →ₗ[ℚ] (↥P → ℚ)) (q : Tails p a b) :
    V →ₗ[ℚ] ℚ := (test p a b q.val).comp D

variable (D : V →ₗ[ℚ] (↥P → ℚ))

theorem all_tests (v : V) (h : ∀ j, periods p a b D j v = 0) (q : P) :
    test p a b q (D v) = 0 := by
  by_cases e : q = if p < q.val then b else a
  · change D v q - D v (if p < q.val then b else a) = 0
    exact sub_eq_zero.mpr (congrArg (D v) e)
  · exact h ⟨q,e⟩

theorem rank_interior (hp : p ∉ P) (inj : Function.Injective ((normalize a).comp D))
    (b : P) : Module.rank ℚ (LinearMap.pi (periods p a b D)).ker ≤ 1 :=
  rank_le_one D _ hp inj (b := b) (all_tests D)

theorem rank_endpoint (right : ∀ q : P, p < q.val)
    (inj : Function.Injective ((normalize b).comp D)) :
    Module.rank ℚ (LinearMap.pi (periods p b b D)).ker = 0 := by
  apply endpoint_rank_zero D _ right inj
  intro v hv q hq
  exact (test_right (a := b) (b := b) (D v) q hq).symm.trans (all_tests D v hv q)

end
end Quadrisecants.TailEvaluation
