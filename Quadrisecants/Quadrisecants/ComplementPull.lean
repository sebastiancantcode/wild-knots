import Quadrisecants.ComplementGroups
import Mathlib.Analysis.Normed.Operator.Basic

/-! Pull back a homology functor by a linear change of coordinates.
Using inverse images keeps unions, intersections, and complements
definitionally compatible with the structure maps. -/
namespace Quadrisecants.Complement.Groups
open Set
noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pull (F : Groups Y) (e : E ≃L[ℝ] Y) : Groups E where
  H U := F.H (e.symm ⁻¹' U)
  group _ := F.group _
  map h := F.map (preimage_mono h)
  ident _ := F.ident _
  comp s t := F.comp (preimage_mono s) (preimage_mono t)

variable {F : Groups Y} (e : E ≃L[ℝ] Y)

theorem pull_singleton (x : E) : e.symm ⁻¹' ({x} : Set E) = {e x} := by
  ext y
  exact e.symm_apply_eq

theorem pull_mem {x : E} {K : Set E} (hx : x ∈ K) : e x ∈ e.symm ⁻¹' K :=
  show e.symm (e x) ∈ K from (e.symm_apply_apply x).symm ▸ hx

theorem pull_compact {K : Set E} (hK : IsCompact K) : IsCompact (e.symm ⁻¹' K) :=
  e.symm.toHomeomorph.isCompact_preimage.mpr hK

theorem pull_subsingleton {x : E} (h : Subsingleton (F.H ({e x}ᶜ : Set Y))) :
    Subsingleton ((F.pull e).H ({x}ᶜ : Set E)) := by
  change Subsingleton (F.H (e.symm ⁻¹' ({x} : Set E))ᶜ)
  rw [pull_singleton e x]
  exact h

theorem pull_localZero (h : F.LocalZero) : (F.pull e).LocalZero := by
  intro K hk w x hx zero
  have h₁ : {e x} ⊆ e.symm ⁻¹' ({x} : Set E) := singleton_subset_iff.mpr (pull_mem e rfl)
  have blank : F.res (singleton_subset_iff.mpr (pull_mem e hx)) w = 0 := by
    have hz : F.res (preimage_mono (singleton_subset_iff.mpr hx) (f := e.symm)) w = 0 := zero
    exact (F.res_comp h₁ (preimage_mono (singleton_subset_iff.mpr hx)) w).symm.trans
      ((congrArg (F.res h₁) hz).trans (map_zero _))
  obtain ⟨V,op,hv,van⟩ := h (pull_compact e hk) w (e x) (pull_mem e hx) blank
  refine ⟨e ⁻¹' V,op.preimage e.continuous,hv,?_⟩
  have s : e.symm ⁻¹' (K ∩ e ⁻¹' V) ⊆ (e.symm ⁻¹' K) ∩ V := by
    intro y hy
    exact ⟨hy.1,(e.apply_symm_apply y) ▸ (show e (e.symm y) ∈ V from hy.2)⟩
  exact (F.res_comp s inter_subset_left w).symm.trans
    ((congrArg (F.res s) van).trans (map_zero _))

theorem pull_separated (h : F.Separated) : (F.pull e).Separated := by
  intro A B ha hb sub
  have t : ((e.symm ⁻¹' A) ∩ (e.symm ⁻¹' B)).Subsingleton :=
    fun _ hx _ hy => e.symm.injective (sub hx hy)
  exact h (pull_compact e ha) (pull_compact e hb) t

end
end Quadrisecants.Complement.Groups
