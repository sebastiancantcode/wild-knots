import Quadrisecants.Frame
import Quadrisecants.FaceRegion

/-!
# Two remaining planar inputs, stated independently of knots

A compact path P in a two-sphere bounds each component U of its complement.
The statements below concern the closure of U and a disk parametrization
at points which do not disconnect P. They are hypotheses, not axioms.
-/

namespace Quadrisecants.Face

open Set Metric

variable {S : Type*} [TopologicalSpace S]

/-- The obstacle is a path image with at least two values, and U is one
of its complementary components. -/
def PathDomain (P U : Set S) : Prop :=
  (∃ x y : S, ∃ p : Path x y, range p = P) ∧ P.Nontrivial ∧
    ∃ z ∉ P, U = connectedComponentIn Pᶜ z

/-- An arc in P with both ends accessible in the sense of closure.
The rest of P is connected. Require the whole arc to lie in the closure. -/
def ArcBoundary (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ P U : Set S, PathDomain P U → ∀ (β : ℝ → S) (a b : ℝ), a < b →
    ContinuousOn β (Icc a b) → InjOn β (Icc a b) → β '' Icc a b ⊆ P →
    IsPreconnected (P \ β '' Icc a b) → β a ∈ closure U → β b ∈ closure U →
      β '' Icc a b ⊆ closure U

/-- A continuous extension from the disk with singleton fibers at non-cut
points of the obstacle on the face boundary. -/
def Extension (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ P U : Set S, PathDomain P U → ∃ φ : ℂ → S, ContinuousOn φ (closedBall 0 1) ∧
    InjOn φ (ball 0 1) ∧ (∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W)) ∧
    φ '' ball 0 1 = U ∧ MapsTo φ (sphere 0 1) P ∧ closure U ⊆ φ '' closedBall 0 1 ∧
    ∀ z ∈ P ∩ closure U, IsPreconnected (P \ {z}) →
      (closedBall 0 1 ∩ φ ⁻¹' {z}).Subsingleton

theorem filling_of_closure {P U A V : Set S} (he : Extension S)
    (hp : PathDomain P U) (ha : A ⊆ P) (hm : V ∩ P ⊆ A)
    (hv : V ⊆ closure U) (hn : ∀ z ∈ V ∩ P, IsPreconnected (P \ {z})) :
    Nonempty (Separator.Filling A V) := by
  obtain ⟨φ,hc,hi,ho,hu,hb,hcov,hf⟩ := he P U hp
  obtain ⟨z,_,hz⟩ := hp.2.2
  refine ⟨⟨P,ha,hm,φ,hc,hi,ho,?_,hb,hv.trans hcov,?_⟩⟩
  · rw [hu,hz]
    exact disjoint_left.mpr fun _ h => connectedComponentIn_subset _ _ h
  · intro t ht
    exact hf t ⟨ht.2,hv ht.1⟩ (hn t ht)

end Quadrisecants.Face
