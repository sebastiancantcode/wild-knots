import Quadrisecants.CutPushout

/-!
# Finite generation from the two group pushouts

Only the local square is used to descend the affine action. The square
in the whole complement kills characters. The two exterior groups can
therefore differ.
-/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace SupportDrop CutLabels CategoryTheory GrpCat

universe u

variable {E H S C R P : Type u} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P₀ : Patch w L U} {ε : ℝ}
    (m : P₀.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V) [Group H] [Group S] [Group C] [Group R] [Group P]

include m h c s

/-- Both gluing hypotheses and the agreement on the surface follow
from the group pushouts. No finite generating lists are required. -/
theorem finite_range_of_pushouts {φ : FundamentalGroup ↥O o →* H} {ψ : C →* H}
    {i : S →* FundamentalGroup ↥O o} {j : S →* C}
    {a : FundamentalGroup ↥O o →* P} {b : R →* P} {k : S →* R}
    (A : F.Presentation (rho φ) (restricted (Patch.mapPoint P₀) (Patch.solid P₀) O))
    (near : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (whole : IsPushout (ofHom i) (ofHom k) (ofHom a) (ofHom b))
    (acyclic : Subsingleton (Group.Abelianization P)) (fg : i.range.FG)
    (hi : LocallyIndicable φ.range) (tree : TreeInput (FundamentalGroup ↥O o) φ.range) :
    Group.FG φ.range := by
  obtain ⟨T, surf⟩ := cut_generators fg
  exact m.finite_range h c s F A (agree_of_isPushout near) (glues_of_isPushout near _)
    (gluesCharacters_of_isPushout whole) (trivial_of_abelianization acyclic) T surf hi tree

end Quadrisecants.Family.Patch.Moving
