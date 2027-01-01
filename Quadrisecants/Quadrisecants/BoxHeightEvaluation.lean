import Quadrisecants.ArcTails
import Quadrisecants.TailEvaluation
import Quadrisecants.TailNaturality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Integral evaluations and the central class

We need only the surjectivity and naturality parts of the integral
Alexander duality description of the complement. Representatives
on the exterior parameters are allowed an arbitrary additive constant
for each based loop. A difference of evaluations removes that choice.
-/

namespace Quadrisecants.Family
open Set TailEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L O U : Set E} {A : ParamArc L}

omit [NormedSpace ℝ E] in
theorem ParamArc.exterior_restrict (A : ParamArc L) (s : O ⊆ U) :
    A.exterior U ⊆ A.exterior O :=
  fun _ h => ⟨h.1, fun t => h.2 (s t)⟩

/-- The input from integral duality, for a fixed parametrized arc. -/
structure IntegralEvaluations (A : ParamArc L) where
  eval : ∀ {O : Set E}, IsOpen O → Convex ℝ O → (x : ↥(O \ L)) →
    FundamentalGroup ↥(O \ L) x → LocallyConstant (A.exterior O) ℤ
  add : ∀ {O : Set E} (op : IsOpen O) (cv : Convex ℝ O) (x : ↥(O \ L)) g h,
    ∃ c : ℤ, ∀ q, eval op cv x (g * h) q = eval op cv x g q + eval op cv x h q + c
  surj : ∀ {O : Set E} (op : IsOpen O) (cv : Convex ℝ O) (x : ↥(O \ L))
    (u : LocallyConstant (A.exterior O) ℤ), ∃ g c, ∀ q, eval op cv x g q = u q + c
  natural : ∀ {O U : Set E} (op : IsOpen O) (cv : Convex ℝ O)
    (ou : IsOpen U) (cu : Convex ℝ U) (s : O ⊆ U) (x : ↥(O \ L))
    (g : FundamentalGroup ↥(O \ L) x),
    ∃ c : ℤ, ∀ q : A.exterior U, eval op cv x g (inclusion (A.exterior_restrict s) q) =
      eval ou cu _ (FundamentalGroup.map
        (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := L) s)) x g) q + c

/-- A loop in the smaller open set has height one in the larger one
whenever two exterior parameters of the larger set straddle the center. -/
theorem IntegralEvaluations.unit (I : IntegralEvaluations A)
    (op : IsOpen O) (cv : Convex ℝ O) (ou : IsOpen U) (cu : Convex ℝ U)
    (s : O ⊆ U) (ho : (0 : E) ∈ O) (x : ↥(O \ L))
    (a b : A.exterior U) (ha : a.val ≤ A.p) (hb : A.p ≤ b.val) :
    let i := ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := L) s)
    ∃ h : FundamentalGroup ↥(U \ L) (i x) →* Multiplicative ℤ,
      ∃ g, (h (FundamentalGroup.map i x g)).toAdd = 1 := by
  let i := ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := L) s)
  let h := differenceCharacter (fun g q => I.eval ou cu (i x) g q) b a (I.add ou cu (i x))
  obtain ⟨g, c, hg⟩ := I.surj op cv x (step ℤ (A.missing ho))
  obtain ⟨d, hd⟩ := I.natural op cv ou cu s x g
  refine ⟨h, g, ?_⟩
  change I.eval ou cu (i x) (FundamentalGroup.map i x g) b -
    I.eval ou cu (i x) (FundamentalGroup.map i x g) a = 1
  rw [← add_sub_add_right_eq_sub _ _ d, ← hd b, ← hd a, hg, hg, add_sub_add_right_eq_sub]
  exact endpoint_difference (A.missing ho) ha hb

end Quadrisecants.Family
