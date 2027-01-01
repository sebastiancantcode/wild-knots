import Quadrisecants.CrossingWindow
import Quadrisecants.SecantPatch
import Quadrisecants.ShiftMark
import Quadrisecants.WildGerm

/-!
# Secant boxes at a wild point

A neighborhood without infinitely many markings supplies a fixed arc
and a fixed pair of remote visits. The target neighborhood may then
be made as small as desired. All hits of the *full curve* inside the
resulting box are accounted for.
-/

namespace Quadrisecants.Face
open Set Metric Wild Local Family
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem DiskTheorem.wild_patch (h : DiskTheorem (sphere (0:E) 1))
    (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) (hL : IsClosed (range k))
    {p : E} (hp : p ∈ wildSet (range k)) {U : Set E} (hu : U ∈ 𝓝 p) :
    let L := (fun x => x - p) '' (range k)
    (marked (range k ∩ U)).Infinite ∨
    ∃ K ⊆ (fun x => x - p) '' (range k ∩ U), marked K = ∅ ∧
      ∃ w : Window K, ∀ O ∈ 𝓝 (0:E), ∃ V ⊆ O, IsOpen V ∧ 0 ∈ V ∧ V ∩ L ⊆ K ∧
        Nonempty (Patch w L V) := by
  intro L
  rcases h.wild_germ hd hk hp hu with inf | ⟨γ,B,hB,hc,hi,h0,sub,hg,hm,⟨c⟩⟩
  · exact .inl inf
  let K := (fun x => x - p) '' (γ '' Icc (-B) B)
  have em : marked K = ∅ := marked_sub hm p
  have hw : Nonempty (Window K) := by
    have hw' := c.window hB hc hi hm
    unfold Crossing.arc at hw'
    rw [h0] at hw'
    exact hw'
  obtain ⟨w⟩ := hw
  have h0L : (0:E) ∈ L := ⟨p,hp.1,sub_self p⟩
  refine .inr ⟨K,image_mono sub,em,w,?_⟩
  intro O ho
  have nh : (fun x => x - p) ⁻¹' O ∈ 𝓝 p :=
    (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (by simpa using ho)
  obtain ⟨V,op,hv,inc,localK⟩ := cut_target hg nh
  exact ⟨V,inc.trans (image_preimage_subset _ _),op,hv,localK,
    w.patch (closed_sub hL p) h0L em op hv localK⟩

end Quadrisecants.Face

