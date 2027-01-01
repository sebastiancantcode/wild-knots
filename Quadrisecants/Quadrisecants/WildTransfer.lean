import Quadrisecants.MovingTransfer
import Quadrisecants.WildPatch

/-!
# From an interior wild point to affine descent

The disk theorem is an input. All smaller targets of the same patch use
the actual secant columns, with the same nonzero total winding number.
-/

namespace Quadrisecants
open Set Metric Wild Local Family Trace
open scoped Topology

theorem Face.DiskTheorem.wild_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Face.DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) (hL : IsClosed (range k))
    {p : E} (hp : p ∈ wildSet (range k)) {U : Set E} (hu : U ∈ 𝓝 p)
    (ι M N : Type*) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    let L := (fun x => x - p) '' (range k)
    (marked (range k ∩ U)).Infinite ∨
    ∃ K ⊆ (fun x => x - p) '' (range k ∩ U), marked K = ∅ ∧
      ∃ w : Window K, Nonempty (Coordinates w) ∧
        ∀ O ∈ 𝓝 (0:E), ∃ V ⊆ O, IsOpen V ∧ 0 ∈ V ∧ V ∩ L ⊆ K ∧
          ∃ (P : Patch w L V) (r : ℝ), P.Moving r ∧ ball 0 r ⊆ V ∧
            ∀ B ⊆ ball (0 : E) r, ∀ {W : ι → Set ↥B}
              {g : ι → ι → ↥B → (M →ₗ[ℚ] M)} {q : M →ₗ[ℚ] N} {d : ι → ι → ↥B → N}
              (A : Atlas (restricted P.mapPoint P.solid B) W g q d), Descends A := by
  intro L
  rcases h.wild_patch_coords hd hk hL hp hu with inf | ⟨K,sub,hm,w,⟨c⟩,hw⟩
  · exact .inl inf
  refine .inr ⟨K,sub,hm,w,⟨c⟩,?_⟩
  intro O ho
  obtain ⟨V,hV,op,h0,loc,⟨P⟩⟩ := hw O ho
  obtain ⟨r,hr⟩ := P.moving
  refine ⟨V,hV,op,h0,loc,P,r,hr,hr.contained,?_⟩
  intro B s W g q d A
  exact hr.transfer hm c s A

end Quadrisecants
