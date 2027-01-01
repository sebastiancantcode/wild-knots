import Quadrisecants.ArcDuality
import Quadrisecants.BoxRationalize
import Quadrisecants.BoxContraction

/-! Integral and rational applications of the same duality isomorphisms. -/

namespace Quadrisecants.Family
open Set Metric Trace Projective TailEvaluation Patch.Faces LiftedPaths SupportDrop
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {A : ParamArc L}

theorem ArcDuality.rational (H : ArcDuality A) : Nonempty (RationalEvaluations A) := by
  choose D inj ev using fun (X : ArcRegion A) (x : ↥(X.O \ X.J)) =>
    rationalization (fun g => ⇑(H.eval X x g)) (H.add X x) (H.inj X x)
  refine ⟨⟨D,inj,?_⟩⟩
  intro X Y arc region x g f
  obtain ⟨u,hu⟩ := ev X x g
  obtain ⟨v,hv⟩ := ev Y (f x) (FundamentalGroup.map f x g)
  obtain ⟨c,hc⟩ := H.natural X Y arc region x g
  refine ⟨c + u - v,fun z => ?_⟩
  change D X x (Projective.d 1 g) (inclusion (X.restrict Y arc region) z) =
    D Y (f x) (Projective.d 1 (FundamentalGroup.map f x g)) z + _
  rw [hu, hv, hc z, Int.cast_add]
  ring

variable [FiniteDimensional ℝ E] {δ : ℝ}

theorem LocalBox.abelian_of_duality (C : LocalBox L δ) (hd : Module.finrank ℝ E = 3)
    (H : ArcDuality C.A) (ind : ∀ o : C.O, LocallyIndicable (C.Γ o))
    (lift : ∀ o : C.O, Nonempty (KernelPeriods (C.φ o))) :
    AbelianIn C.inclusion :=
  C.abelian hd H.rational.some ind lift H.integral

end
end Quadrisecants.Family
