import Quadrisecants.BoxBoundary
import Quadrisecants.VanKampenCollar
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Transport the group of a punctured convex frontier to the round sphere. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K B : Set E}

private def flatten (U A : Set E) :
    ↥(((Subtype.val : U → E) ⁻¹' A)ᶜ) ≃ₜ ↥(U \ A) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem frontier_model (op : IsOpen B) (cv : Convex ℝ B) (ne : B.Nonempty)
    (co : IsCompact (closure B)) (hk : IsClosed K) (hit : (K ∩ frontier B).Nonempty) :
    ∃ Q : Set ↥(sphere (0:E) 1), IsCompact Q ∧ Q.Nonempty ∧
      Nonempty (↥(frontier B \ K) ≃ₜ ↥Qᶜ) := by
  obtain ⟨e,_,_,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    cv (op.interior_eq.symm ▸ ne) (co.isBounded.subset subset_closure)
  have eq : e '' (frontier B \ K) = sphere (0:E) 1 \ e '' K := by
    rw [image_sdiff e.injective,hf]
  let Q := (Subtype.val : sphere (0:E) 1 → E) ⁻¹' (e '' K)
  have cl : IsClosed Q := (e.isClosedMap _ hk).preimage continuous_subtype_val
  obtain ⟨x,hx,hb⟩ := hit
  have hs := hf.subset (mem_image_of_mem e hb)
  exact ⟨Q,cl.isCompact,⟨⟨e x,hs⟩,mem_image_of_mem e hx⟩,
    ⟨((e.image _).trans (.setCongr eq)).trans (flatten _ _).symm⟩⟩

omit [FiniteDimensional ℝ E] in
theorem sphere_pc (hd : Module.finrank ℝ E = 3) : PathConnectedSpace (sphere (0:E) 1) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [hd]; norm_num)) 0 zero_le_one)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem frontier_free_of_model (pc : IsPathConnected (frontier B \ K))
    {Q : Set ↥(sphere (0:E) 1)} (e : ↥(frontier B \ K) ≃ₜ ↥Qᶜ)
    (h : IsPathConnected Qᶜ → ∀ o : ↥Qᶜ, ∃ T : Type u,
      Nonempty (FundamentalGroup ↥Qᶜ o ≃* FreeGroup T))
    (x : ↥(frontier B \ K)) :
    ∃ T : Type u, Nonempty (FundamentalGroup ↥(frontier B \ K) x ≃* FreeGroup T) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  obtain ⟨T,⟨f⟩⟩ := h (isPathConnected_iff_pathConnectedSpace.mpr e.pathConnectedSpace) (e x)
  exact ⟨T,⟨(VanKampen.induced e.toHomotopyEquiv x).trans f⟩⟩

end
end Quadrisecants.BoundaryGrid
