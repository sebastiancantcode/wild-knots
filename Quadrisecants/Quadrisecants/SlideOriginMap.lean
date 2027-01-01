import Quadrisecants.SlideOrigin
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractions imply trivial action on slide loops

The slide takes place in a larger target. The basepoint of a loop may
move during the contraction. Its track cancels after passage to paths
modulo homotopy relative to the endpoints.
-/

namespace Quadrisecants.Trace.BasedFrame

open Set Path.Homotopic.Quotient
noncomputable section
local notation "cls" => Path.Homotopic.Quotient.mk

variable {X Y Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  {f : X → Y} {D : Set X}

theorem loop_of_null {m : C(X,Z)} (h : m.Nullhomotopic) {x : X} (p : Path x x) :
    cls (p.map m.continuous) = .refl (m x) := by
  obtain ⟨w, ⟨H⟩⟩ := h
  have a := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  rw [mk_trans, mk_trans] at a
  change (cls (p.map m.continuous)).trans (cls (H.evalAt x)) =
    (cls (H.evalAt x)).trans (.refl ((ContinuousMap.const X w) x)) at a
  rw [trans_refl] at a
  have b := congrArg (fun q : Path.Homotopic.Quotient (m x) ((ContinuousMap.const X w) x) =>
    q.trans (cls (H.evalAt x)).symm) a
  simp only [trans_assoc, trans_symm, trans_refl] at b
  exact b

/-- Closing the slide loop through the selected chart preserves triviality
in the ambient fundamental group, even for charts away from its basepoint. -/
theorem slideWord_map_eq_one (hf : Continuous f) (e : C(Y,Z))
    (hnull : (e.comp (⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩ : C(D,Y))).Nullhomotopic)
    (x : D) (p : Path x x) (i : ι) :
    FundamentalGroup.map e o (F.slideWord hf p i i) = 1 := by
  have he : cls ((p.map (hf.comp continuous_subtype_val)).map e.continuous) =
      .refl (e (f x)) := loop_of_null hnull p
  obtain ⟨r, hr⟩ := mk_surjective (F.r i (f x))
  unfold slideWord word
  change FundamentalGroup.map e o (FundamentalGroup.fromPath
    (((F.r i (f x)).trans (cls (p.map (hf.comp continuous_subtype_val)))).trans
      (F.r i (f x)).symm)) = 1
  rw [← hr]
  change FundamentalGroup.fromPath (cls
    (((r.trans (p.map (hf.comp continuous_subtype_val))).trans r.symm).map e.continuous)) = 1
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans, mk_symm,
    he, trans_refl, trans_symm]
  rfl

end
end Quadrisecants.Trace.BasedFrame
