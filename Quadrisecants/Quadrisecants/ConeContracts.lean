import Quadrisecants.SlideRegion

/-! The entire restricted source is covered by two opens on which
the map into the full arc complement is nullhomotopic. The clear
segments go to opposite caps of the full secant columns. -/

namespace Quadrisecants.Family.Patch
open Set Slides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U O : Set E} {w : Window K} (P : Patch w L U)

theorem contracting_cover (e : O ⊆ U \ L) (hL : IsClosed L) :
    ∃ S : Bool → Set (P.Domain O), (∀ s, IsOpen (S s)) ∧ (∀ x, ∃ s, x ∈ S s) ∧
      ∀ s, ContractsAfter (P.continuous_restriction O) (ContinuousMap.inclusion e) (S s) := by
  let _ : ContractibleSpace P.R.base := P.R.contractible
  let dir : Bool → Side := fun b => if b then .down else .up
  have hx (x : P.Domain O) : P.unitBox (P.units O x) ∉ L := by
    rw [P.units_spec]
    exact (e x.property.2).2
  refine ⟨fun s => clear (dir s) P.unitBox (P.units O) L,
    fun s => open_clear (dir s) P.unitBox (P.units O) hL, ?_,
    fun s => P.after_inclusion e (contracts_clear (dir s) (P.units O) P.box_maps
      (P.box_caps (dir s)))⟩
  intro x
  by_cases h : x ∈ hit .up P.unitBox (P.units O) L
  · exact ⟨true, hit_subset_opposite_clear .up (Subset.refl L) P.box_one hx h⟩
  · exact ⟨false, h⟩

end Quadrisecants.Family.Patch
