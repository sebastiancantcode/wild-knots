import Quadrisecants.Collar
import Mathlib.Analysis.Complex.Basic

namespace Quadrisecants.Separator

open Set Metric Collar

/-- A parametrized subdisk containing the trimmed path. Its open disk
contains the path off the contact set and avoids the obstacle. -/
theorem parametrized_separator {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {P : Set ℂ} {φ : ℂ → Y} (hne : P.Nonempty) (hsub : P ⊆ closedBall 0 1)
    (hc : IsCompact P) {K : Set Y} (hφ : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (ball 0 1)) (ho : ∀ V ⊆ ball 0 1, IsOpen V → IsOpen (φ '' V))
    (hd : Disjoint (φ '' ball 0 1) K) (hb : MapsTo φ (sphere 0 1) K)
    (hf : ∀ y ∈ (φ '' P) ∩ K, (closedBall 0 1 ∩ φ ⁻¹' {y}).Subsingleton) :
    ∃ g : ℂ → Y, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      IsOpen (g '' ball 0 1) ∧ φ '' P ⊆ g '' closedBall 0 1 ∧
      g '' closedBall 0 1 ∩ K = (φ '' P) ∩ K ∧
      (φ '' P) \ K ⊆ g '' ball 0 1 ∧ Disjoint (g '' ball 0 1) K := by
  let e := shrink hne hsub
  have he : e '' closedBall 0 1 = disk P := shrink_closedBall hne hsub
  have hm : MapsTo e (closedBall 0 1) (disk P) := mapsTo_iff_image_subset.mpr he.subset
  have hop : e '' ball 0 1 = interior (disk P) := by
    rw [← he, ← e.image_interior, interior_closedBall _ one_ne_zero]
  have hi' : InjOn φ (P ∩ sphere 0 1) := by
    rintro x ⟨hx, hu⟩ z ⟨hz, _⟩ heq
    exact hf (φ x) ⟨⟨x, hx, rfl⟩, hb hu⟩ ⟨hsub hx, rfl⟩ ⟨hsub hz, heq.symm⟩
  have hgi : InjOn (φ ∘ e) (closedBall 0 1) :=
    (injOn_disk hne hsub hc hi (hd.mono_right hb.image_subset) hi').comp e.injective.injOn hm
  refine ⟨φ ∘ e, (hφ.mono (disk_subset P)).comp e.continuous.continuousOn hm, hgi, ?_⟩
  simp only [image_comp, hop, he]
  have hP : φ '' P ⊆ φ '' disk P := image_mono (subset_disk hsub)
  refine ⟨ho _ (interior_subset_ball P) isOpen_interior, hP, ?_, ?_,
    hd.mono_left (image_mono (interior_subset_ball P))⟩
  · refine Subset.antisymm ?_ (fun _ h => ⟨hP h.1, h.2⟩)
    rw [image_disk_inter hne hsub hc hd hb]
    rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hb hu⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hk⟩
    have hu : x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (hsub hx)).lt_or_eq.resolve_right
        fun h => hk (hb (mem_sphere_zero_iff_norm.mpr h)))
    exact ⟨x, strictly_inside hne hsub ⟨hx, hu⟩, rfl⟩

end Quadrisecants.Separator
