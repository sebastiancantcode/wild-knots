import Mathlib.Analysis.Convex.PathConnected

open Set

namespace Quadrisecants.Slit

variable {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X}

/-- A continuous curve in `S` on a closed interval joins its endpoint values,
including when the interval degenerates to one point. -/
theorem join_of_interval {f : ℝ → X} {a b : ℝ} (hle : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : MapsTo f (Icc a b) S) :
    JoinedIn S (f a) (f b) := by
  have h : JoinedIn (Icc a b) a b := .of_segment_subset (segment_eq_Icc hle).subset
  exact (h.map hc).mono hm.image_subset

/-- Give a real parametrization on the unit interval of a path in `S`. -/
theorem parametrize (h : JoinedIn S x y) :
    ∃ β : ℝ → X, ContinuousOn β (Icc 0 1) ∧ β 0 = x ∧ β 1 = y ∧ MapsTo β (Icc 0 1) S := by
  refine ⟨h.somePath.extend, h.somePath.continuous_extend.continuousOn,
    h.somePath.extend_zero, h.somePath.extend_one, ?_⟩
  intro t ht
  rw [Path.extend_apply _ ht]
  exact h.somePath_mem _

/-- Follow the first curve, connect the two terminal values inside `S`, then
traverse the second curve in reverse. -/
theorem join_intervals {f g : ℝ → X} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hfm : MapsTo f (Icc a b) S)
    (hg : ContinuousOn g (Icc c d)) (hgm : MapsTo g (Icc c d) S)
    (h : JoinedIn S (f b) (g d)) :
    ∃ β : ℝ → X, ContinuousOn β (Icc 0 1) ∧ β 0 = f a ∧ β 1 = g c ∧ MapsTo β (Icc 0 1) S :=
  parametrize (((join_of_interval hab hf hfm).trans h).trans (join_of_interval hcd hg hgm).symm)

end Quadrisecants.Slit
