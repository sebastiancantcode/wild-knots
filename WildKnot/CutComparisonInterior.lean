module

public import WildKnot.CutComparisonExteriorCut
public import WildKnot.SingularPhase

@[expose] public section

/-!
# Comparing axes on the common inner neighborhood

The meridional function is literally the same on the two restrictions.
A bounded lift of the difference of angular functions therefore supplies
the full change of phase there.
-/

namespace WildKnot.Energy
noncomputable section
open Set

variable (K : Curves) {s : BallFamily} {q p : AngularAxis}

theorem innerIncl (hq : s.outer ⊆ q.domain) : s.inner \ range K ⊆ domain K q :=
  fun _ h => ⟨hq (s.inside h.1),h.2⟩

def innerPhase (hq : s.outer ⊆ q.domain) :=
  (phases K q).comp (ContinuousMap.inclusion (innerIncl K hq))

def innerChange (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) :
    PhaseChange (innerPhase K hq) (innerPhase K hp) where
  g := g.comp (ContinuousMap.inclusion (show s.inner \ range K ⊆ s.outer from
    fun _ h => s.inside h.1))
  B := B
  bound x := (hg ⟨x.val,s.inside x.property.1⟩).1
  congr x := (hg ⟨x.val,s.inside x.property.1⟩).2
  winding _ _ := rfl

end
end WildKnot.Energy
