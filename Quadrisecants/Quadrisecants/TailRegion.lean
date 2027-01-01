import Quadrisecants.ArcTails
import Quadrisecants.TailFace
import Quadrisecants.TailNaturality
import Quadrisecants.SlideSource

/-! The two endpoints of a tail lie outside its cut region.
Naturality of degree-zero evaluations gives the required scalar
character on the larger complement. -/

namespace Quadrisecants.Family.Patch.Faces
open Set Slides Trace Projective TailEvaluation
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U B : Set E} {w : Window K} {P : Patch w L U} (M : P.Faces B)
    (A : ParamArc L)

def tailCut (q : A.exterior B) : P.Cut (B \ L) :=
  M.cut (A.tail_closed q.property.1) (A.tail_sub q.property.1)
    (show A.k q ∉ B from q.property.2)

def region (q : A.exterior B) : Set E :=
  let C := M.tailCut A q
  inwardRegion C.side C.z C.a U

def outside (q : A.exterior B) : Set ℝ := A.interval q \ A.k ⁻¹' M.region A q

theorem initial (q : A.exterior B) : q.val ∈ M.outside A q := by
  refine ⟨?_, M.cut_out (A.tail_closed q.property.1) (A.tail_sub q.property.1)
    (show A.k q ∉ B from q.property.2)⟩
  unfold ParamArc.interval
  split
  · exact left_mem_Icc.mpr q.property.1.2
  · exact right_mem_Icc.mpr q.property.1.1

theorem restricts (hB : B ⊆ U) (q : A.exterior B) : M.outside A q ⊆ A.exterior B := by
  intro x h
  exact ⟨A.interval_sub q.property.1 h.1, fun hx => h.2
    (M.cut_in (A.tail_closed q.property.1) (A.tail_sub q.property.1)
      (show A.k q ∉ B from q.property.2) hB hx)⟩

theorem finalPoint (q : A.exterior B) {r : A.exterior B}
    (eq : r.val = if A.p < q.val then A.b else A.a) (out : A.k r ∉ U) :
    r.val ∈ M.outside A q := by
  refine ⟨?_, fun h => out h.1⟩
  rw [eq]
  unfold ParamArc.interval
  split
  · exact right_mem_Icc.mpr q.property.1.2
  · exact left_mem_Icc.mpr q.property.1.1

include M in
theorem zero_mem : (0 : E) ∈ B :=
  (M.box _).mpr (fun i => by rw [map_zero,abs_zero]; exact M.pos i)

theorem common (op : IsOpen B) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ B ∧
      ∀ q, (M.tailCut A q).ClearOver (Subtype.val ⁻¹' W) := by
  obtain ⟨C,hc,ha,hj⟩ := A.gap op M.zero_mem
  obtain ⟨W,ow,hw,sub,free⟩ := P.common_open hc ha op M.zero_mem (B \ L)
  exact ⟨W,ow,hw,fun _ hx => (sub hx).1,fun q => free _ (hj q)⟩

end
end Quadrisecants.Family.Patch.Faces
