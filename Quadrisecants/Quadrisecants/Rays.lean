import Quadrisecants.Straighten
import Quadrisecants.Angular

/-!
# Pulling local flatness back through a radial change of coordinates
-/

namespace Quadrisecants.Rays

open Set Metric Filter
open scoped Topology
open Quadrisecants.Wild

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_flat {K : Set E} {p : E} (e : OpenPartialHomeomorph E E)
    (hs : K ⊆ e.source) (hp : p ∈ e.source)
    (h : FlatAt (e '' K) (e p)) : FlatAt K p := by
  obtain ⟨f,a,b,hf,hab,hg⟩ := h
  refine ⟨e.trans f,a,b,⟨hp,hf⟩,hab,?_⟩
  filter_upwards [e.open_source.mem_nhds hp, (e.continuousAt hp).eventually hg] with x hx he
  rw [OpenPartialHomeomorph.trans_apply,← he]
  exact ⟨fun h => mem_image_of_mem _ h,fun ⟨y,hy,hyx⟩ => (e.injOn (hs hy) hx hyx) ▸ hy⟩

theorem flat_at_sub {K : Set E} (p : E)
    (h : FlatAt ((fun y => y - p) '' K) 0) : FlatAt K p := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  apply pull_flat e (fun _ _ => trivial) (show p ∈ e.source from trivial)
  change FlatAt ((fun y => y - p) '' K) (p - p)
  rwa [sub_self]

end Ambient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem of_new_radius {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (e : OpenPartialHomeomorph E E) (hs : MapsTo γ (Icc (-B) B) e.source)
    (hp : 0 ∈ e.source) (h0 : e 0 = 0)
    (hr : ∀ t ∈ Icc (-B) B, ‖e (γ t)‖ = |t|) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  apply pull_flat e hs.image_subset hp
  rw [h0, image_image]
  exact Straighten.radial_arc hB (e.continuousOn.comp hc hs)
    (e.injOn.comp hi hs) hr

end Quadrisecants.Rays

