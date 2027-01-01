import Quadrisecants.Local
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Reduction to the interior of one compact arc

All statements here use the ambient germ of the subset. In particular the
definition of flatness uses a homeomorphism on an open ambient neighborhood
and agreement with a straight affine line on a possibly smaller neighborhood.
This allows restricting the parameter interval before attempting to straighten
the arc. The reduction applies to any charted one-manifold without boundary.
-/

namespace Quadrisecants.Wild

open Set Filter AffineSubspace
open scoped Topology
open Quadrisecants.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The germ of the pair (ambient space, K) is the germ of an affine line,
after an ambient change of coordinates. We use this only at members of K. -/
def FlatAt (K : Set E) (p : E) : Prop :=
  ∃ (e : OpenPartialHomeomorph E E) (a b : E), p ∈ e.source ∧ a ≠ b ∧
    ∀ᶠ x in 𝓝 p, x ∈ K ↔ e x ∈ line[ℝ, a, b]

def wildSet (K : Set E) : Set E := {p ∈ K | ¬ FlatAt K p}

lemma flatAt_congr {K L : Set E} {p : E} (h : K =ᶠ[𝓝 p] L) :
    FlatAt K p ↔ FlatAt L p := by
  unfold FlatAt
  have h' (e : OpenPartialHomeomorph E E) (a b : E) :
      (∀ᶠ x in 𝓝 p, x ∈ K ↔ e x ∈ line[ℝ, a, b]) ↔
      (∀ᶠ x in 𝓝 p, x ∈ L ↔ e x ∈ line[ℝ, a, b]) := by
    apply eventually_congr
    filter_upwards [h] with x hx
    exact iff_congr hx Iff.rfl
  simp only [h']

lemma isOpen_flat (K : Set E) : IsOpen {p | FlatAt K p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨e,a,b,hs,hne,h⟩
  filter_upwards [e.open_source.mem_nhds hs, eventually_eventually_nhds.mpr h] with y hy he
  exact ⟨e,a,b,hy,hne,he⟩

lemma closed_wildSet {K : Set E} (hc : IsClosed K) : IsClosed (wildSet K) :=
  hc.inter (isOpen_flat K).isClosed_compl

lemma marked_mono {K L : Set E} (h : K ⊆ L) : marked K ⊆ marked L :=
  fun _ hQ => ⟨hQ.1.trans h, hQ.2⟩

omit [NormedSpace ℝ E] in
/-- Shrinking in the ambient space and shrinking in the domain both work.
The closed arc has the same germ as the full embedding at the marked point. -/
theorem shrink_arc {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) (s : S) {U : Set E} (hu : U ∈ 𝓝 (k s)) :
    ∃ (g : ℝ → E) (B : ℝ), 0 < B ∧
      ContinuousOn g (Icc (-B) B) ∧ InjOn g (Icc (-B) B) ∧ g 0 = k s ∧
      g '' Icc (-B) B ⊆ range k ∩ U ∧ (g '' Icc (-B) B) =ᶠ[𝓝 (k s)] range k := by
  let e := chartAt ℝ s
  let t : ℝ := e s
  let f : ℝ → E := k ∘ e.symm
  have hs : s ∈ e.source := mem_chart_source ℝ s
  have ht : t ∈ e.target := e.map_source hs
  have hf : f t = k s := congrArg k (e.left_inv hs)
  have hc : ContinuousOn f e.target :=
    hk.continuous.comp_continuousOn e.symm.continuousOn
  have hi : InjOn f e.target := hk.injective.comp_injOn e.symm.injOn
  have huu : f ⁻¹' U ∈ 𝓝 t := by
    apply (hc.continuousAt (e.open_target.mem_nhds ht)).preimage_mem_nhds
    rwa [hf]
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) huu)
  let I := Icc (t-δ/2) (t+δ/2)
  have hI : I ⊆ e.target ∩ f ⁻¹' U := by
    intro x hx
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have hdom : I ⊆ e.target := hI.trans inter_subset_left
  have hnear : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  let J := Icc (-(δ/2)) (δ/2)
  let shift := fun x => t + x
  have hsI : MapsTo shift J I := by
    intro x hx
    change t - δ/2 ≤ t + x ∧ t + x ≤ t + δ/2
    constructor <;> linarith [hx.1,hx.2]
  have heq : (f ∘ shift) '' J = f '' I := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,hsI hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨x - t,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      simp [shift]
  refine ⟨f ∘ shift, δ/2, half_pos hδ,
    (hc.mono hdom).comp (continuous_const.add continuous_id).continuousOn hsI,
    (hi.mono hdom).comp (fun _ _ _ _ h => add_left_cancel h) hsI, by simpa [shift] using hf, ?_⟩
  rw [heq]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨e.symm x,rfl⟩,(hI hx).2⟩
  · have hp : k ⁻¹' (f '' I) ∈ 𝓝 s := by
      filter_upwards [e.open_source.mem_nhds hs, (e.continuousAt hs).preimage_mem_nhds hnear]
        with y hy hye
      exact ⟨e y,hye,congrArg k (e.left_inv hy)⟩
    rw [hk.isInducing.nhds_eq_comap] at hp
    obtain ⟨V,hV,hcomp⟩ := mem_comap.mp hp
    filter_upwards [hV] with y hy
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨v,rfl⟩
      exact hcomp hy

/-- The local geometric assertion to be proved. It makes no global
assumptions on how the arc might be completed to a circle. -/
def ArcStraightening (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f : ℝ → E) (a t b : ℝ), a < t → t < b →
    ContinuousOn f (Icc a b) → InjOn f (Icc a b) →
    marked (f '' Icc a b) = ∅ → FlatAt (f '' Icc a b) (f t)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S] {k : S → E}

theorem local_of_straightening (hs : ArcStraightening E) (hk : Topology.IsEmbedding k)
    {p : E} (hp : p ∈ wildSet (range k)) : HasLocalQuad (range k) p := by
  obtain ⟨⟨s,rfl⟩, hw⟩ := hp
  intro U hu
  obtain ⟨f,B,hB,hc,hi,hft,hsub,hg⟩ := shrink_arc hk s hu
  by_contra he
  have hn : marked (f '' Icc (-B) B) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Q hQ
    exact he ⟨Q,marked_mono (hsub.trans inter_subset_left) hQ,
      hQ.1.trans (hsub.trans inter_subset_right)⟩
  apply hw
  apply (flatAt_congr hg).mp
  have flat := hs f (-B) 0 B (neg_lt_zero.mpr hB) hB hc hi hn
  rwa [hft] at flat

/-- Once the arc statement is supplied, no other global tameness or
compactness theorem is needed for this version with a specified wild point. -/
theorem infinite_of_straightening (hs : ArcStraightening E) (hk : Topology.IsEmbedding k)
    (hw : (wildSet (range k)).Nonempty) : (marked (range k)).Infinite := by
  obtain ⟨p,hp⟩ := hw
  exact infinite_marked (local_of_straightening hs hk hp)

end Quadrisecants.Wild

