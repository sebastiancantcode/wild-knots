import Quadrisecants.LiftedSplitPathModel

/-!
# Continuous input for the finite realization

All loops have a common geometric basepoint on the overlap. Read their
fundamental group classes with inverse sign because concatenation of
grid words puts the edge traversed first on the left.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]

abbrev forget {U : Set Space} {x y : U} (p : Path x y) : Path x.val y.val :=
  p.map continuous_subtype_val

structure LoopModel (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J)
    (U V W : Set Space) where
  cover : U ∪ V = W
  sub : U ∩ V ⊆ W
  x : ↥(U ∩ V)
  seam : S → Path x x
  left : G → Path (ContinuousMap.inclusion sub x) (ContinuousMap.inclusion sub x)
  right : J → Path (ContinuousMap.inclusion sub x) (ContinuousMap.inclusion sub x)
  compareLeft : ∀ s, Deformation U (forget (seam s))
    (forget (x := ContinuousMap.inclusion sub x) (y := ContinuousMap.inclusion sub x) (left (i s)))
  compareRight : ∀ s, Deformation V (forget (seam s))
    (forget (x := ContinuousMap.inclusion sub x) (y := ContinuousMap.inclusion sub x) (right (j s)))
  productLeft : ∀ g h, Deformation U (forget (left (g*h)))
    ((forget (left g)).trans (forget (left h)))
  productRight : ∀ g h, Deformation V (forget (right (g*h)))
    ((forget (right g)).trans (forget (right h)))
  eS : FundamentalGroup ↥(U ∩ V) x →* S
  eW : FundamentalGroup W (ContinuousMap.inclusion sub x) →* Γ
  commute : ∀ g, eW (FundamentalGroup.map (ContinuousMap.inclusion sub) x g) = φ (i (eS g))
  seamValue : ∀ s, eS (FundamentalGroup.fromPath (.mk (seam s))) = s⁻¹
  leftValue : ∀ g, eW (FundamentalGroup.fromPath (.mk (left g))) = (φ g)⁻¹
  rightValue : ∀ g, eW (FundamentalGroup.fromPath (.mk (right g))) = (ψ g)⁻¹

end
end Quadrisecants.LiftedSplit.Grid.Twist
