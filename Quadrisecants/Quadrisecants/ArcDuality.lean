import Quadrisecants.BoxRational
import Quadrisecants.BoxHeight

/-!
# One integral duality input

An integral first homology model modulo constants on the exterior
parameters supplies the evaluations for both kinds of tails.
-/

namespace Quadrisecants.Family
open Set Metric Trace Projective TailEvaluation Patch.Faces
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {A : ParamArc L}

structure ArcDuality (A : ParamArc L) where
  eval : ∀ (X : ArcRegion A) (x : ↥(X.O \ X.J)),
    FundamentalGroup ↥(X.O \ X.J) x → LocallyConstant X.exterior ℤ
  add : ∀ X x g h, ∃ c : ℤ, ∀ a, eval X x (g*h) a = eval X x g a + eval X x h a + c
  inj : ∀ X x g, (∃ c : ℤ, ∀ a, eval X x g a = c) → Group.Abelianization.of g = 1
  surj : ∀ X x (u : LocallyConstant X.exterior ℤ), ∃ g c, ∀ a, eval X x g a = u a + c
  natural : ∀ (X Y : ArcRegion A) (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O)
    (x : ↥(X.O \ X.J)) (g : FundamentalGroup ↥(X.O \ X.J) x),
    let f := ContinuousMap.inclusion (X.incl Y arc region)
    ∃ c : ℤ, ∀ z : Y.exterior,
      eval X x g (Set.inclusion (X.restrict Y arc region) z) =
      eval Y (f x) (FundamentalGroup.map f x g) z + c

namespace ArcDuality
variable (H : ArcDuality A)

def full (A : ParamArc L) {O : Set E} (op : IsOpen O) (cv : Convex ℝ O) : ArcRegion A :=
  ⟨Icc A.a A.b, ⟨A.a,A.b,A.base.1.trans A.base.2,rfl⟩, Subset.rfl, L, A.image, O, op, cv⟩

def integral : IntegralEvaluations A where
  eval op cv := H.eval (full A op cv)
  add op cv := H.add (full A op cv)
  surj op cv := H.surj (full A op cv)
  natural op cv ou cu s := H.natural (full A op cv) (full A ou cu) Subset.rfl s

/-- With no exterior parameters the abelianization is trivial. -/
theorem acyclic (X : ArcRegion A) (x : ↥(X.O \ X.J)) (he : X.exterior = ∅)
    (H : ArcDuality A) : Subsingleton (Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x)) := by
  have kill (g : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x)) : g = 1 := by
    obtain ⟨v,rfl⟩ := Group.Abelianization.surjective_of _ g
    exact H.inj X x v ⟨0,fun a => (notMem_empty a.val (he.subset a.property)).elim⟩
  exact ⟨fun g h => (kill g).trans (kill h).symm⟩

end ArcDuality
end
end Quadrisecants.Family
