import Quadrisecants.SlitDisk
import Quadrisecants.OrientedZero
import Quadrisecants.Shear

/-!
# Angular obstruction with only the continuous disk extension as planar input

The coincidence set is compact, splits by radial order, and can be
sheared onto a line. The disk extension itself remains a hypothesis.
-/

namespace Quadrisecants.Face
open Set Metric Families EndsOfPairs Angular Wild Local
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {γ : ℝ → E} {B : ℝ}

theorem DiskTheorem.straighten (h : DiskTheorem (sphere (0:E) 1))
    (hd : Module.finrank ℝ E = 3) : Slit.ArcTheorem := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  obtain ⟨v,hv⟩ : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  exact Double.straighten (sphere_puncture hd) h ⟨v,hv⟩

theorem DiskTheorem.flat (h : DiskTheorem (sphere (0:E) 1))
    (hd : Module.finrank ℝ E = 3)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : Windows.AtMostTwo γ B) {k : ℝ → sphere (0:E) 1}
    (hk : ∀ t ∈ domain B, (k t : E) = look γ t) (hz : Zero k (domain B)) :
    FlatAt (γ '' Icc (-B) B) (γ 0) :=
  flat_of_zero hd (h.straighten hd) (h.arc_boundary (sphere_puncture hd))
    (h.extension (sphere_puncture hd)) hB hc hi htwo hk hz

structure Crossing (γ : ℝ → E) (B : ℝ) where
  k : ℝ → sphere (0:E) 1
  pole : sphere (0:E) 1
  σ : sphere (0:E) 1 → ℂ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  ck : ContinuousOn k (domain B)
  angle : ∀ t ∈ domain B, (k t : E) = look γ t
  plane : Plane pole σ
  ab : a < b
  bu : b < u
  uv : u < v
  left : Icc a b ⊆ domain B
  right : Icc u v ⊆ domain B
  off : pole ∉ k '' Icc a b ∪ k '' Icc u v
  obstructed : ¬ BoundaryLift (phase σ (σ ∘ k) ∘ k) a b u v
  data : OrientedZero γ k σ B a b u v

theorem DiskTheorem.crossing (h : DiskTheorem (sphere (0:E) 1))
    (hd : Module.finrank ℝ E = 3)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : Windows.AtMostTwo γ B) (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) :
    Nonempty (Crossing γ B) := by
  obtain ⟨k,ck,hk,hb⟩ := rectangle hd (h.straighten hd)
    (h.arc_boundary (sphere_puncture hd)) (h.extension (sphere_puncture hd))
    hB hc hi htwo hw
  obtain ⟨o,σ,p,a,b,u,v,ab,bu,uv,sa,su,ho,hs,ht,hn,hit⟩ := hb.realized hd ck
  exact ⟨⟨k,o,σ,a,b,u,v,ck,hk,p,ab,bu,uv,sa,su,ho,hn,
    BadBox.oriented_zeros hB hc hi hk p bu sa su ho hs ht hit⟩⟩

omit [FiniteDimensional ℝ E] in
theorem Crossing.shear (c : Crossing γ B) (hm : marked (γ '' Icc (-B) B) = ∅) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    ∃ (g : ℝ → ℝ) (hg : Continuous g), (∀ z ∈ Z, g z.1 = z.2) ∧
      Shear.shear g hg '' Z = (Prod.fst '' Z) ×ˢ ({0} : Set ℝ) :=
  Shear.straighten c.data.compact (c.data.projections hm).1

theorem DiskTheorem.wild (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ Nonempty (Crossing γ B) := by
  rcases Recurrence.local_arc hk hp hu with alt | ⟨γ,B,hB,hc,hi,h0,sub,empty,hw⟩
  · exact .inl alt
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,empty,h.crossing hd hB hc hi
    (fiber_encard_le_two hi ⟨neg_nonpos.mpr hB.le,hB.le⟩ empty) hw⟩

end Quadrisecants.Face
