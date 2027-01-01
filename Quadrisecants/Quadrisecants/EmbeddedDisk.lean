import Quadrisecants.Collar
import Mathlib.Analysis.Complex.Basic

/-!
# The interior and boundary images of an embedded disk

Continuity and injectivity are needed only on the closed disk. Openness
of the image of the open disk is a separate assumption.
-/

namespace Quadrisecants.Separator

open Set Metric

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem disk_facts {g : ℂ → X} (hc : ContinuousOn g (closedBall 0 1))
    (hi : InjOn g (closedBall 0 1)) (ho : IsOpen (g '' ball 0 1)) :
    let D := g '' closedBall 0 1
    let L := g '' sphere 0 1
    IsClosed D ∧ L ⊆ D ∧ IsOpen (D \ L) ∧ D ⊆ closure (D \ L) ∧
      D \ L = g '' ball 0 1 := by
  dsimp only
  rw [← hi.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  refine ⟨((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed,
    image_mono sphere_subset_closedBall, ho, ?_, rfl⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
  exact hc.image_closure

/-- Apply the same facts to the radial subdisk. The injectivity hypothesis
is supplied by `Collar.injOn_disk` even when the original boundary map
is injective only at the prescribed contacts. -/
theorem collar_facts {P : Set ℂ} {φ : ℂ → X} (hn : P.Nonempty)
    (hs : P ⊆ closedBall 0 1) (hc : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (Collar.disk P))
    (ho : ∀ U ⊆ ball 0 1, IsOpen U → IsOpen (φ '' U)) :
    let D := φ '' Collar.disk P
    let L := φ '' frontier (Collar.disk P)
    IsClosed D ∧ L ⊆ D ∧ IsOpen (D \ L) ∧ D ⊆ closure (D \ L) ∧
      D \ L = φ '' interior (Collar.disk P) := by
  let e := Collar.shrink hn hs
  have he : e '' closedBall 0 1 = Collar.disk P := Collar.shrink_closedBall hn hs
  have hm : MapsTo e (closedBall 0 1) (Collar.disk P) := mapsTo_iff_image_subset.mpr he.subset
  have cg : ContinuousOn (φ ∘ e) (closedBall 0 1) :=
    (hc.mono (Collar.disk_subset P)).comp e.continuous.continuousOn hm
  have ig := hi.comp e.injective.injOn hm
  have hb : e '' ball 0 1 = interior (Collar.disk P) := by
    rw [← he, ← e.image_interior, interior_closedBall _ one_ne_zero]
  have hf : e '' sphere 0 1 = frontier (Collar.disk P) := by
    rw [← he, ← e.image_frontier, frontier_closedBall _ one_ne_zero]
  have og : IsOpen ((φ ∘ e) '' ball 0 1) := by
    rw [image_comp, hb]
    exact ho _ (Collar.interior_subset_ball P) isOpen_interior
  simpa only [image_comp, he, hf, hb] using disk_facts cg ig og

end Quadrisecants.Separator
