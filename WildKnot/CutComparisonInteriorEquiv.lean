module

public import WildKnot.CutComparisonInterior
public import WildKnot.SingularGauge
public import WildKnot.EnergyCuts

@[expose] public section

/-! # Completed inner homology under a change of axis -/

namespace WildKnot.Energy
noncomputable section
open Set

variable (K : Curves) {s : BallFamily} {q p : AngularAxis}

def innerEquiv (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) (r : ℕ) :
    (cells (innerPhase K hq) r).all.H₁ ≃ₗ[Coeff] (cells (innerPhase K hp) r).all.H₁ :=
  (innerChange K hq hp g B hg).equiv r

def innerPart (q : AngularAxis) (s : BallFamily) (r : ℕ) :=
  part (phases K q) r (Subtype.val ⁻¹' (s.inner \ range K))

def innerPartEquiv (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) (r : ℕ) :
    (innerPart K q s r).H₁ ≃ₗ[Coeff] (innerPart K p s r).H₁ :=
  ((inclusionEquiv r (phases K q) (innerIncl K hq)).symm.trans
    (innerEquiv K hq hp g B hg r)).trans (inclusionEquiv r (phases K p) (innerIncl K hp))

end
end WildKnot.Energy
