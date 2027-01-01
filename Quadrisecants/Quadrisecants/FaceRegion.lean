import Quadrisecants.Region
import Quadrisecants.ParamDisk

namespace Quadrisecants.Separator

open Set Metric

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- A parametrization of a face bounded by the obstacle `K`. Boundary
fibers may have multiple points away from the contacts with `V`. -/
structure Filling (U V : Set X) where
  K : Set X
  sub : U ⊆ K
  meet : V ∩ K ⊆ U
  φ : ℂ → X
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (ball 0 1)
  opened : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W)
  outside : Disjoint (φ '' ball 0 1) K
  boundary : MapsTo φ (sphere 0 1) K
  covers : V ⊆ φ '' closedBall 0 1
  unique : ∀ y ∈ V ∩ K, (closedBall 0 1 ∩ φ ⁻¹' {y}).Subsingleton

/-- Shrink the face around the compact preimage of the second visit.
The resulting closed disk is embedded even at its boundary. -/
theorem Filling.region [T2Space X] (f : Filling U V) (hv : IsCompact V)
    (hne : V.Nonempty) : Nonempty (Region U V) := by
  let P := closedBall (0 : ℂ) 1 ∩ f.φ ⁻¹' V
  have hsub : P ⊆ closedBall 0 1 := inter_subset_left
  have hc : IsCompact P := (isCompact_closedBall _ _).of_isClosed_subset
    (f.cont.preimage_isClosed_of_isClosed isClosed_closedBall hv.isClosed) hsub
  have he : f.φ '' P = V := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := f.covers hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hp : P.Nonempty := image_nonempty.mp (he.symm ▸ hne)
  obtain ⟨g, cg, ig, og, hg, hmeet, hin, hout⟩ :=
    parametrized_separator hp hsub hc f.cont f.inj f.opened f.outside f.boundary
      (by rw [he]; exact f.unique)
  rw [he] at hg hmeet hin
  refine ⟨⟨g, cg, ig, og, hg, ?_, ?_, hout.mono_right f.sub⟩⟩
  · exact Subset.antisymm
      (fun _ h => ⟨h.1, (hmeet.subset ⟨h.2, f.sub h.1⟩).1⟩)
      (fun _ h => ⟨h.1, hg h.2⟩)
  · exact fun _ h => hin ⟨h.1, fun hk => h.2 (f.meet ⟨h.1, hk⟩)⟩

end Quadrisecants.Separator
