module

public import WildKnot.CutComparisonExteriorAxes

@[expose] public section

/-!
# Simultaneous exterior cuts for changing axes

Choose a single closed neighborhood inside the given family of balls.
Both the exterior and its overlap with the ball family admit finite good
covers. The choice of neighborhood is independent of the angular axes
and of the specialization degree.
-/

namespace WildKnot.Energy
noncomputable section
open Set

structure ExteriorCut (K : Curves) (s : BallFamily) where
  Z : Set Ambient
  closed : IsClosed Z
  inside : range K ⊆ Z
  sub : Z ⊆ s.inner
  tiles : ConvexCover Zᶜ

namespace ExteriorCut
variable {K : Curves} {s : BallFamily} (A : ExteriorCut K s) (q : AngularAxis)

def choose (h : range K ⊆ s.inner) : ExteriorCut K s := Classical.choice (by
  obtain ⟨Z,hZ,hk,hs,⟨T⟩⟩ := ConvexCover.closed_neighborhood s.isOpen h
  exact ⟨⟨Z,hZ,hk,hs,T⟩⟩)

theorem outerIncl : q.domain \ A.Z ⊆ domain K q :=
  fun _ h => ⟨h.1,fun hk => h.2 (A.inside hk)⟩

theorem overlapIncl (hq : s.outer ⊆ q.domain) : s.inner \ A.Z ⊆ domain K q :=
  fun _ h => A.outerIncl q ⟨hq (s.inside h.1),h.2⟩

def outerCover : GoodCover ((phases K q).comp (ContinuousMap.inclusion (A.outerIncl q))) :=
  Classical.choice (by
    obtain ⟨T,hT⟩ := ConvexCover.axis q
    exact (hT.inter A.tiles).good _ (fun _ => rfl))

def overlapCover (hq : s.outer ⊆ q.domain) :
    GoodCover ((phases K q).comp (ContinuousMap.inclusion (A.overlapIncl q hq))) :=
  Classical.choice (by
    obtain ⟨T,hT⟩ := ConvexCover.axis q
    exact ((hT.refine (ConvexCover.balls s) (s.inside.trans hq)).inter A.tiles).good _
      (fun _ => rfl))

end ExteriorCut
end
end WildKnot.Energy
