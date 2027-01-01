import Quadrisecants.CornerLine
import Quadrisecants.Solid
import Quadrisecants.FiberCut

namespace Quadrisecants.Family

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L U : Set E}

/-- Coordinates recording the two endpoints of each secant independently. -/
structure Coordinates (w : Window K) where
  x : Base → ℝ
  y : Base → ℝ
  cx : Continuous x
  cy : Continuous y
  pair : Set.InjOn (fun i => (x i, y i)) w.D
  first : ∀ i ∈ w.D, ∀ j ∈ w.D, w.p.point i = w.p.point j ↔ x i = x j
  second : ∀ i ∈ w.D, ∀ j ∈ w.D, w.q.point i = w.q.point j ↔ y i = y j
  apart : ∀ i ∈ w.D, ∀ j ∈ w.D, w.p.point i ≠ w.q.point j

namespace Patch

variable {w : Window K} (P : Patch w L U)

/-- On a fiber the base point determines the height. -/
theorem fiber_fst (c : Coordinates w) (a : E) :
    Set.InjOn Prod.fst (P.solid ∩ P.mapPoint ⁻¹' {a}) := by
  intro i hi j hj e
  have d := P.sub hi.1.1
  have he : P.mapPoint i = P.mapPoint j :=
    (show P.mapPoint i = a from hi.2).trans (show P.mapPoint j = a from hj.2).symm
  unfold mapPoint at he
  rw [← e] at he
  exact Prod.ext e (Secant.column_injective (P.order _ hi.1.1).2 (c.apart _ d _ d) he)

/-- A repeated first coordinate and a repeated second coordinate at the
same fiber point would force four different endpoints onto one line. -/
theorem noCorner (h : Local.marked K = ∅) (c : Coordinates w) (a : E) :
    Fiber.NoCorner (P.solid ∩ P.mapPoint ⁻¹' {a}) (c.x ∘ Prod.fst) (c.y ∘ Prod.fst) := by
  intro i hi
  by_cases H : ∃ j ∈ P.solid ∩ P.mapPoint ⁻¹' {a}, c.x j.1 = c.x i.1 ∧ j ≠ i
  · right
    obtain ⟨j, hj, hx, hji⟩ := H
    intro k hk hy
    by_contra hki
    have di := P.sub hi.1.1
    have dj := P.sub hj.1.1
    have dk := P.sub hk.1.1
    have ep := (c.first _ dj _ di).mpr hx
    have eq := (c.second _ dk _ di).mpr hy
    have hpu : w.p.point i.1 ≠ w.p.point k.1 := fun e =>
      hki (P.fiber_fst c a hk hi (c.pair dk di (Prod.ext ((c.first _ dk _ di).mp e.symm) hy)))
    have hqv : w.q.point i.1 ≠ w.q.point j.1 := fun e =>
      hji (P.fiber_fst c a hj hi (c.pair dj di (Prod.ext hx ((c.second _ dj _ di).mp e.symm))))
    have hij : Columns.point (w.p.point j.1) (w.q.point j.1) j.2 = a := hj.2
    have hik : Columns.point (w.p.point k.1) (w.q.point k.1) k.2 = a := hk.2
    rw [ep] at hij
    rw [eq] at hik
    have hip : Columns.point (w.p.point i.1) (w.q.point i.1) i.2 = a := hi.2
    have hor := P.order _ hi.1.1
    have hz := hi.1.2.2.trans_lt hor.1
    have inj := Secant.column_injective hor.2 (c.apart _ di _ di)
    have far := inj.ne (hz.trans hor.2).ne
    have near := inj.ne hz.ne
    rw [Secant.column_far] at far
    rw [Secant.column_near hor.2] at near
    exact Fiber.corner_line h (w.p.mem _ di) (w.q.mem _ di) (w.p.mem _ dk) (w.q.mem _ dj)
      (c.apart _ di _ di) hpu (c.apart _ di _ dj) (c.apart _ dk _ di).symm hqv
      (c.apart _ dk _ dj) (hip ▸ far) (hip ▸ near) hip hij hik
  · exact .inl fun j hj hx => Classical.byContradiction fun hji => H ⟨j, hj, hx, hji⟩

end Patch
end Quadrisecants.Family
