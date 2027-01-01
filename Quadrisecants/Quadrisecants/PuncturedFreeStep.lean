import Quadrisecants.PuncturedFreeBase

/-! Van Kampen for a convex strip separating a new puncture
from an existing closed obstacle. -/

namespace Quadrisecants.PuncturedFree
open Set Metric VanKampen ContactFree
open scoped ContinuousMap

variable {A U V Z : Set ℂ} {p : ℂ}

theorem split (oa : IsOpen A) (ov : IsOpen V) (ca : Convex ℝ A) (cv : Convex ℝ V)
    (cov : A ∪ V = U) (meet : (A ∩ V).Nonempty) (notmem : p ∉ A) (mem : p ∈ V)
    (cl : IsClosed Z) (dis : Disjoint Z V) (left : IsPathConnected (A \ Z)) :
    IsPathConnected (U \ insert p Z) ∧
      ∃ i : A \ Z ⊆ U \ insert p Z, ∀ x : ↥(A \ Z),
        Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) x) := by
  let T := U \ insert p Z
  have incl : A \ Z ⊆ T := by
    rintro x ⟨hx, hz⟩
    exact ⟨cov ▸ (Or.inl hx : x ∈ A ∪ V), fun h => h.elim
      (fun he => notmem (he ▸ hx)) hz⟩
  have cover : T ⊆ (A \ Z) ∪ V := by
    rintro x ⟨hx, hz⟩
    rw [← cov] at hx
    exact hx.imp_left fun h => ⟨h, fun he => hz (Or.inr he)⟩
  have strip : (A \ Z) ∩ V = A ∩ V :=
    Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩)
      fun _ h => ⟨⟨h.1, fun m => disjoint_left.mp dis m h.2⟩, h.2⟩
  have right : T ∩ V = V \ {p} := by
    ext x
    constructor
    · exact fun h => ⟨h.2, fun e => h.1.2 (Or.inl e)⟩
    · rintro ⟨h, he⟩
      refine ⟨⟨cov ▸ (Or.inr h : x ∈ A ∪ V), ?_⟩, h⟩
      exact fun m => m.elim he fun m' => disjoint_left.mp dis m' h
  have eqv : Nonempty (↥(T ∩ V) ≃ₕ Circle) := by
    rw [right]
    exact punctured ov cv mem
  obtain ⟨e⟩ := eqv
  have ne : ((A \ Z) ∩ V).Nonempty := strip.symm ▸ meet
  let _ : ContractibleSpace ↥((A \ Z) ∩ V) := by
    rw [strip]
    exact (ca.inter cv).contractibleSpace meet
  let C : CollarCover (A \ Z) V T :=
    ⟨oa.sdiff cl, ov, incl, cover, left, connected e,
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩
  obtain ⟨x, hx, hv⟩ := ne
  refine ⟨?_, incl, C.adjoins hx hv (cyclic e _)⟩
  have decomp : T = (A \ Z) ∪ (T ∩ V) := Subset.antisymm
    (fun y h => (cover h).imp_right fun v => ⟨h, v⟩)
    (union_subset incl inter_subset_left)
  change IsPathConnected T
  rw [decomp]
  exact left.union (connected e) ⟨x, hx, incl hx, hv⟩

end Quadrisecants.PuncturedFree
