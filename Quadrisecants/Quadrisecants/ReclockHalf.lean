import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

namespace Quadrisecants.Double

open Set unitInterval

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- Reparametrize an injectively mapped half-circle to follow a given arc
with the same endpoints. -/
theorem reindex_half {a : I → X} {p : I → Y} {f : Y → X}
    (ca : Continuous a) (ia : Function.Injective a) (cp : Continuous p)
    (cf : Continuous f) (sub : ∀ t, f (p t) ∈ range a)
    (h0 : f (p 0) = a 0) (h1 : f (p 1) = a 1)
    (inj : Function.Injective (fun t => f (p t))) :
    ∃ r : I ≃ₜ I, r 0 = 0 ∧ r 1 = 1 ∧ ∀ t, f (p (r t)) = a t := by
  choose g hg using sub
  have cg : Continuous g := by
    apply (ca.isClosedEmbedding ia).toIsEmbedding.continuous_iff.mpr
    rw [show a ∘ g = f ∘ p from funext hg]
    exact cf.comp cp
  have ig : Function.Injective g := by
    intro s t h
    exact inj ((hg s).symm.trans ((congrArg a h).trans (hg t)))
  have g0 : g 0 = 0 := ia ((hg 0).trans h0)
  have g1 : g 1 = 1 := ia ((hg 1).trans h1)
  have sg : Function.Surjective g := by
    have cover := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one) cg.continuousOn
    rw [g0, g1] at cover
    intro y
    obtain ⟨x, _, hx⟩ := cover (show y ∈ Icc (0 : I) 1 from y.property)
    exact ⟨x, hx⟩
  let e := (cg.isClosedEmbedding ig).toIsEmbedding.toHomeomorphOfSurjective sg
  refine ⟨e.symm, e.injective ((e.apply_symm_apply 0).trans g0.symm),
    e.injective ((e.apply_symm_apply 1).trans g1.symm), fun t => ?_⟩
  exact (hg (e.symm t)).symm.trans (congrArg a (e.apply_symm_apply t))

end Quadrisecants.Double
