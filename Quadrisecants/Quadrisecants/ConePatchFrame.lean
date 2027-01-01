import Quadrisecants.BasedCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-! Balls cover each open subset of a real normed space.
On a path connected subset these balls supply coherent base paths. -/

namespace Quadrisecants.Trace.BasedFrame
open Set Metric

theorem open_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} [PathConnectedSpace ↥Y] (op : IsOpen Y) (o : Y) :
    ∃ U : ↥Y → Set ↥Y, Nonempty (BasedFrame o U) ∧
      (∀ i, IsOpen (U i)) ∧ (∀ y, ∃ i, y ∈ U i) := by
  choose r hr sub using fun i : Y => Metric.isOpen_iff.mp op i.val i.property
  let U (i : Y) := (Subtype.val : Y → E) ⁻¹' ball i.val (r i)
  refine ⟨U,exists_frame o U ?_, fun _ => isOpen_ball.preimage continuous_subtype_val,
    fun i => ⟨i,mem_ball_self (hr i)⟩⟩
  intro i
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  have h : ball i.val (r i) ⊆ range (Subtype.val : Y → E) :=
    fun x hx => ⟨⟨x,sub i hx⟩,rfl⟩
  unfold U
  rw [image_preimage_eq_of_subset h]
  let _ := (convex_ball i.val (r i)).contractibleSpace ⟨i.val,mem_ball_self (hr i)⟩
  exact SimplyConnectedSpace.ofContractible _

end Quadrisecants.Trace.BasedFrame
