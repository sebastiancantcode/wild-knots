import Quadrisecants.Universal

namespace Quadrisecants.Face

open Set Filter Metric Wild Local Angular
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Keep the relative neighborhood supplied by the local chart, so the
arc exhibiting the crossing contains the entire germ of the embedding. -/
theorem DiskTheorem.wild_germ (h : DiskTheorem (sphere (0:E) 1))
    (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      γ '' Icc (-B) B ∈ 𝓝[range k] p ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ Nonempty (Crossing γ B) := by
  obtain ⟨⟨s, rfl⟩, hw⟩ := hp
  by_cases hl : HasLocalQuad (range k ∩ U) (k s)
  · exact .inl (infinite_marked hl)
  unfold HasLocalQuad at hl
  push Not at hl
  obtain ⟨V, hV, hn⟩ := hl
  obtain ⟨γ, B, hB, hc, hi, h0, sub, hg⟩ := shrink_arc hk s (inter_mem hu hV)
  have hs : γ '' Icc (-B) B ⊆ range k ∩ U :=
    fun _ hx => ⟨(sub hx).1, (sub hx).2.1⟩
  have he : marked (γ '' Icc (-B) B) = ∅ :=
    eq_empty_of_forall_notMem fun Q hQ =>
      hn Q (marked_mono hs hQ) (fun _ hx => (sub (hQ.1 hx)).2.2)
  have hnear := nhdsWithin_le_iff.mp (nhdsWithin_eq_iff_eventuallyEqSet.mpr hg).ge
  refine .inr ⟨γ, B, hB, hc, hi, h0, hs, hnear, he, h.crossing hd hB hc hi
    (fiber_encard_le_two hi ⟨neg_nonpos.mpr hB.le, hB.le⟩ he) ?_⟩
  rw [h0]
  exact fun hf => hw ((flatAt_congr hg).mp hf)

end Quadrisecants.Face
