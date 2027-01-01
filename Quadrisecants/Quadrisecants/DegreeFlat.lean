import Quadrisecants.FrameExists
import Quadrisecants.FaceClosure
import Quadrisecants.OriginalCharts
import Quadrisecants.Scales

/-!
# From arguments around rectangles to local flatness

The three planar statements are explicit hypotheses. In particular,
the two assertions about complementary domains of compact paths are
independent of any knot or its projected pairs.
-/

namespace Quadrisecants.Face

open Set Metric Matching Separator Families EndsOfPairs Angular
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {γ : ℝ → E} {B : ℝ}
  {k : ℝ → sphere (0:E) 1} {h : ℝ → E} {T : Set ℝ} {C : Set (ℝ × ℝ)}

theorem chart_of_zero (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (ha : ArcBoundary (sphere (0:E) 1)) (he : Extension (sphere (0:E) 1))
    (ho : IsOpen T) (hc : ContinuousOn k T)
    (hk : ∀ t ∈ T, (k t : E) = h t) (htwo : ∀ z, {s ∈ T | h s = z}.encard ≤ 2)
    (hz : Zero k T) {p : ℝ × ℝ}
    (hp : p ∈ pairs h T) (eq : C = connectedComponentIn (pairs h T) p)
    (hC : IsCompact C) : Nonempty (ContactChart.Chart h T C) := by
  have h₂ : ∀ w, {t ∈ T | k t = w}.encard ≤ 2 := by
    intro w
    refine (encard_mono ?_).trans (htwo w)
    exact fun t ht => ⟨ht.1,(hk _ ht.1).symm.trans (congrArg Subtype.val ht.2)⟩
  have ep : pairs k T = pairs h T := by
    ext q
    constructor
    · intro e
      exact ⟨e.1,e.2.1,(hk _ e.1.1).symm.trans ((congrArg Subtype.val e.2.2).trans (hk _ e.1.2))⟩
    · intro e
      exact ⟨e.1,e.2.1,Subtype.ext ((hk _ e.1.1).trans (e.2.2.trans (hk _ e.1.2).symm))⟩
  have sub : C ⊆ pairs h T := eq ▸ connectedComponentIn_subset _ _
  have ne : C.Nonempty := ⟨p,eq.symm ▸ mem_connectedComponentIn hp⟩
  rw [← ep] at hp eq
  obtain ⟨F⟩ := frame_exists (sphere_puncture hd) ho hc h₂ hp eq hC
  have sub' : C ⊆ pairs k T := sub.trans ep.symm.subset
  obtain ⟨u,v,hu,huv,hv,htrim⟩ := trim_second F hc sub' ne
  obtain ⟨W,hA,hB⟩ := F.visits sub' hu huv hv htrim
  obtain ⟨f⟩ := F.fill ha he hc h₂ hu huv hv htrim (F.same hc h₂ hz)
  have fill : Nonempty (Filling (k '' W.A) (k '' W.B)) := by rw [hA,hB]; exact ⟨f⟩
  obtain ⟨f'⟩ := fill
  have hnv : (k '' W.B).Nonempty := by
    rw [hB]
    exact (nonempty_Icc.mpr huv.le).image _
  obtain ⟨d⟩ := f'.region (W.cb.image_of_continuousOn (hc.mono W.sb)) hnv
  exact W.chart hd hs hk hc htwo ne sub d

theorem flat_of_zero (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (ha : ArcBoundary (sphere (0:E) 1)) (he : Extension (sphere (0:E) 1))
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : Windows.AtMostTwo γ B)
    (hk : ∀ t ∈ domain B, (k t : E) = look γ t) (hz : Zero k (domain B)) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  have ht : TwoVisits γ B := by
    intro v
    refine (encard_mono ?_).trans (htwo v)
    exact fun _ e => ⟨dom_subset e.1,e.2⟩
  have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  have ck : ContinuousOn k (domain B) :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((continuousOn_angular hc hi h0).mono dom_subset).congr hk)
  apply OriginalCharts.flat (Scales.planar hd hs) hB hc hi htwo hB
  rintro D ⟨⟨p,hp,eq⟩,hD⟩ _
  exact chart_of_zero hd hs ha he (isOpen_Ioo.sdiff isClosed_singleton) ck hk ht hz hp eq hD

end Quadrisecants.Face
