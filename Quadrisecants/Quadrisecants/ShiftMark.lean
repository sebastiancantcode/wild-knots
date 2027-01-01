import Quadrisecants.Local
import Mathlib.Analysis.Normed.Module.Basic

/-! Centering a marked-free arc at the origin and shrinking its target. -/

namespace Quadrisecants.Local

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {K : Set E}

/-- Any marking of the translated set would translate back to a marking. -/
theorem marked_sub [NormedSpace ℝ E] (h : marked K = ∅) (p : E) :
    marked ((fun x => x - p) '' K) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro Q ⟨hQ, hcard, hcol⟩
  have hm : (fun x => x + p) '' Q ∈ marked K := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hQ hx
      simpa only [sub_add_cancel] using hy
    · exact (ncard_image_of_injective Q (fun _ _ he => add_right_cancel he)).trans hcard
    · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
      obtain ⟨a, v, hv⟩ := hcol
      refine ⟨a + p, v, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := hv x hx
      exact ⟨t, add_assoc _ _ _⟩
  rw [h] at hm
  exact hm

theorem closed_sub {L : Set E} (h : IsClosed L) (p : E) :
    IsClosed ((fun x => x - p) '' L) := by
  have he : (fun x => x - p) '' L = (fun x => x + p) ⁻¹' L := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
      fun hx => ⟨x + p, hx, add_sub_cancel_right x p⟩⟩
  rw [he]
  exact h.preimage (continuous_id.add continuous_const)

/-- An ambient open neighborhood of zero sees only the chosen relative
neighborhood along the translated set. No closedness of L is needed. -/
theorem cut_target {p : E} {L U : Set E} (hK : K ∈ 𝓝[L] p) (hu : U ∈ 𝓝 p) :
    ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧ V ⊆ (fun x => x - p) '' U ∧
      V ∩ ((fun x => x - p) '' L) ⊆ (fun x => x - p) '' K := by
  obtain ⟨W, hw, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hK
  obtain ⟨O, hO, ho, hp⟩ := mem_nhds_iff.mp (inter_mem hu hw)
  refine ⟨(fun x => x + p) ⁻¹' O, ho.preimage (continuous_id.add continuous_const),
    by simpa using hp, ?_, ?_⟩
  · exact fun x hx => ⟨x + p, (hO hx).1, add_sub_cancel_right x p⟩
  · rintro _ ⟨hx, y, hy, rfl⟩
    have hm : y ∈ O := by simpa using hx
    exact ⟨y, hs ⟨(hO hm).2, hy⟩, rfl⟩

end Quadrisecants.Local
