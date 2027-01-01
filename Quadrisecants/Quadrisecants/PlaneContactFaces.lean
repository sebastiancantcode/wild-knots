import Quadrisecants.PlaneContact
import Quadrisecants.TailFace

/-! The six box faces have a totally disconnected contact set on the arc. -/

namespace Quadrisecants.Family
open Set Wild
noncomputable section

/-- Carry a statement about parameter contacts back to the ambient arc
using its continuous inverse parameter. -/
theorem ParamArc.contacts {E : Type*} [NormedAddCommGroup E] {L B : Set E} (A : ParamArc L)
    (hd : IsTotallyDisconnected (Icc A.a A.b ∩ A.k ⁻¹' B)) :
    IsTotallyDisconnected (L ∩ B) := by
  obtain ⟨θ,hθ⟩ := A.parameter
  have back {x} (hx : x ∈ L) : θ x ∈ Icc A.a A.b ∧ A.k (θ x) = x := by
    obtain ⟨t,ht,rfl⟩ := A.image.symm.subset hx
    rw [hθ _ ht]
    exact ⟨ht,rfl⟩
  intro T sub conn
  have image : θ '' T ⊆ Icc A.a A.b ∩ A.k ⁻¹' B := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ht,e⟩ := back (sub hx).1
    exact ⟨ht, show A.k (θ x) ∈ B by rw [e]; exact (sub hx).2⟩
  have one := hd _ image (conn.image θ θ.continuous.continuousOn)
  intro x hx y hy
  have e := one (mem_image_of_mem θ hx) (mem_image_of_mem θ hy)
  exact (back (sub hx).1).2.symm.trans ((congrArg A.k e).trans (back (sub hy).1).2)

namespace Patch.Faces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K L U B : Set E} {w : Window K} {P : Patch w L U} (M : P.Faces B)

include M in
theorem open_box : IsOpen B := by
  have eq : B = ⋂ i, {x | |M.z i x| < M.a i} := by
    ext x
    rw [mem_iInter]
    exact M.box x
  rw [eq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (M.z i).continuous_of_finiteDimensional.abs continuous_const

theorem frontier_face {x : E} (hx : x ∈ frontier B) :
    ∃ i, M.z i x = M.a i ∨ M.z i x = -M.a i := by
  rw [M.open_box.frontier_eq] at hx
  have h := hx.2
  rw [M.box,not_forall] at h
  obtain ⟨i,hi⟩ := h
  have cl : IsClosed {y | |M.z i y| ≤ M.a i} :=
    isClosed_le (M.z i).continuous_of_finiteDimensional.abs continuous_const
  have upper : |M.z i x| ≤ M.a i :=
    closure_minimal (fun y hy => ((M.box y).mp hy i).le) cl hx.1
  have eq := upper.antisymm (le_of_not_gt hi)
  refine ⟨i,?_⟩
  rcases le_total 0 (M.z i x) with pos | neg
  · exact .inl ((abs_of_nonneg pos).symm.trans eq)
  · rw [abs_of_nonpos neg] at eq
    exact .inr (neg_eq_iff_eq_neg.mp eq)

variable [Nontrivial E]

include M in
theorem frontier_parameters (A : ParamArc L)
    (hw : ∀ t ∈ Ioo A.a A.b, ¬ FlatAt L (A.k t)) :
    IsTotallyDisconnected (Icc A.a A.b ∩ A.k ⁻¹' frontier B) := by
  let z (i : Fin 3 × Bool) := M.z i.1
  let r (i : Fin 3 × Bool) := if i.2 then M.a i.1 else -M.a i.1
  have off (i) : ∃ w : E, z i w ≠ r i := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    unfold r
    split
    · exact (M.pos i.1).ne
    · exact (neg_lt_zero.mpr (M.pos i.1)).ne'
  have hd := A.totallyDisconnected_planes hw z r off
  intro T sub conn
  refine hd T ?_ conn
  intro t ht
  refine ⟨(sub ht).1, ?_⟩
  obtain ⟨i,hi|hi⟩ := M.frontier_face (sub ht).2
  · exact ⟨(i,true), hi⟩
  · exact ⟨(i,false), hi⟩

include M in
theorem frontier_contacts (A : ParamArc L)
    (hw : ∀ t ∈ Ioo A.a A.b, ¬ FlatAt L (A.k t)) :
    IsTotallyDisconnected (L ∩ frontier B) :=
  A.contacts (M.frontier_parameters A hw)

end Patch.Faces
end
end Quadrisecants.Family
