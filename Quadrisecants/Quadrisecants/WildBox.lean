import Quadrisecants.DegreeFlat
import Quadrisecants.BadBox
import Quadrisecants.BoxHit

/-!
# A boundary obstruction at a wild point

Assuming the stated planar inputs, every small arc without four collinear
points forces a rectangle with no boundary lift. A single pole works for
all choices of plane coordinates at that pole. The rectangle may depend
on the coordinates.
-/

namespace Quadrisecants.Face

open Set Metric Families EndsOfPairs Angular Wild Local
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {γ : ℝ → E} {B : ℝ}

omit [FiniteDimensional ℝ E] in
theorem BadBox.realized (hd : Module.finrank ℝ E = 3)
    {k : ℝ → sphere (0:E) 1} {T : Set ℝ} (hb : BadBox k T) (hc : ContinuousOn k T) :
    ∃ (o : sphere (0:E) 1) (σ : sphere (0:E) 1 → ℂ), Plane o σ ∧
      ∃ a b u v : ℝ, a < b ∧ b < u ∧ u < v ∧ Icc a b ⊆ T ∧ Icc u v ⊆ T ∧
        o ∉ k '' Icc a b ∪ k '' Icc u v ∧
        (∀ s ∈ Icc a b, k s ≠ k u ∧ k s ≠ k v) ∧
        (∀ t ∈ Icc u v, k a ≠ k t ∧ k b ≠ k t) ∧
        ¬ BoundaryLift (phase σ (σ ∘ k) ∘ k) a b u v ∧
        ∃ x ∈ Ioo a b, ∃ t ∈ Ioo u v, k x = k t := by
  obtain ⟨o,h⟩ := hb
  obtain ⟨σ,hs⟩ := plane_exists o (sphere_puncture hd o)
  obtain ⟨a,b,u,v,ab,bu,uv,sa,su,ho,hx,ht,hn⟩ := h σ hs
  exact ⟨o,σ,hs,a,b,u,v,ab,bu,uv,sa,su,ho,hx,ht,hn,
    box_hit_interior hs ab.le uv.le (hc.mono sa) (hc.mono su) ho hx ht hn⟩

theorem rectangle (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (ha : ArcBoundary (sphere (0:E) 1)) (he : Extension (sphere (0:E) 1))
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : Windows.AtMostTwo γ B) (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) :
    ∃ k : ℝ → sphere (0:E) 1, ContinuousOn k (domain B) ∧
      (∀ t ∈ domain B, (k t : E) = look γ t) ∧ BadBox k (domain B) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  have hz : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  obtain ⟨f,hf,hk,_⟩ := Separator.lift_sphere (look γ) (domain B)
    (fun _ h => norm_angular hi hz (dom_subset h))
    ((continuousOn_angular hc hi hz).mono dom_subset)
  exact ⟨f,hf,hk,bad_of_not_zero fun h =>
    hw (flat_of_zero hd hs ha he hB hc hi htwo hk h)⟩

theorem wild_rectangle (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (ha : ArcBoundary (sphere (0:E) 1)) (he : Extension (sphere (0:E) 1))
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧
      ∃ f : ℝ → sphere (0:E) 1, ContinuousOn f (domain B) ∧
        (∀ t ∈ domain B, (f t : E) = look γ t) ∧ BadBox f (domain B) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  rcases Recurrence.local_arc hk hp hu with h | ⟨γ,B,hB,hc,hi,h0,sub,empty,hw⟩
  · exact .inl h
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,empty,rectangle hd hs ha he hB hc hi
    (fiber_encard_le_two hi ⟨neg_nonpos.mpr hB.le,hB.le⟩ empty) hw⟩

end Quadrisecants.Face
