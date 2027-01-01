import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The complementary arcs of a circle, both traversed from the first endpoint
to the second. -/

namespace Quadrisecants.Double

open Set Metric

noncomputable abbrev S := sphere (0 : ℂ) 1

private theorem two_arcs_circle {x y : Circle} (h' : x ≠ y) :
    ∃ p q : unitInterval → Circle, Continuous p ∧ Continuous q ∧
      Function.Injective p ∧ Function.Injective q ∧
      p 0 = x ∧ p 1 = y ∧ q 0 = x ∧ q 1 = y ∧
      range p ∪ range q = univ ∧ range p ∩ range q = {x,y} := by
  let p := Circle.path x y
  let q := (Circle.path y x).symm
  have iq : Function.Injective (q : unitInterval → Circle) := by
    intro s t e
    exact unitInterval.symm_involutive.injective (Circle.path_injective_of_ne h'.symm e)
  have eq : range q = range (Circle.path y x) := Path.symm_range _
  have cover : range p ∪ range q = univ := by
    rw [eq]
    exact Circle.range_path_union_range_path h'
  have meet : range p ∩ range q = {x,y} := by
    rw [eq]
    exact Circle.range_path_inter_range_path h'
  exact ⟨p, q, p.continuous, q.continuous, Circle.path_injective_of_ne h', iq,
    p.source, p.target, q.source, q.target, cover, meet⟩

theorem two_arcs {x y : S} (h : x ≠ y) :
    ∃ p q : unitInterval → ↥S, Continuous p ∧ Continuous q ∧
      Function.Injective p ∧ Function.Injective q ∧
      p 0 = x ∧ p 1 = y ∧ q 0 = x ∧ q 1 = y ∧
      range p ∪ range q = univ ∧ range p ∩ range q = {x,y} := by
  exact two_arcs_circle (x := x) (y := y) h

end Quadrisecants.Double
