import Quadrisecants.EssentialBall

/-! From the planar input at an interior wild point to a family of
secants with essential boundary over a ball. -/

namespace Quadrisecants
open Set Metric Wild Local Family
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine column with two distinct hits beyond its upper cap. -/
def Family.SecantLine (K : Set E) (η : ℝ) (f : ℝ → E) : Prop :=
  Function.Injective f ∧
  (∀ z y t : ℝ, f ((1-t)*z+t*y) = (1-t) • f z + t • f y) ∧
  ∃ x y : ℝ, η < x ∧ x < y ∧ f x ∈ K ∧ f y ∈ K

private theorem old_hits {K : Set E} {η : ℝ} {p q : E}
    (a : η < ‖q‖) (b : ‖q‖ < ‖p‖) (hp : p ∈ K) (hq : q ∈ K) :
    SecantLine K η (Columns.point p q) := by
  have ne : p ≠ q := fun e => b.ne (congrArg norm e.symm)
  unfold SecantLine
  refine ⟨Secant.column_injective b ne,Secant.column_affine ‖p‖ ‖q‖ p q,‖q‖,‖p‖,a,b,?_,?_⟩
  · unfold Columns.point
    rwa [Secant.column_near b]
  · unfold Columns.point
    rwa [Secant.column_far]

theorem Family.Patch.lines {K L U : Set E} {w : Window K} (P : Patch w L U)
    (i : Base) (hi : i ∈ P.R.base) :
    SecantLine K P.η (Columns.point (w.p.point i) (w.q.point i)) :=
  old_hits (p := w.p.point i) (q := w.q.point i) (K := K) (η := P.η)
    (P.order i hi).1 (P.order i hi).2 (w.p.mem i (P.sub hi)) (w.q.mem i (P.sub hi))

/-- Either there are already infinitely many markings, or a fixed
translated arc gives essential secant boxes on arbitrarily small
targets. The graph and its clearance concern the full translated curve. -/
theorem Face.DiskTheorem.wild_family_coords {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Face.DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) (hL : IsClosed (range k))
    {p : E} (hp : p ∈ wildSet (range k)) {U : Set E} (hu : U ∈ 𝓝 p) :
    let L := (fun x => x - p) '' (range k)
    (marked (range k ∩ U)).Infinite ∨
    ∃ K ⊆ (fun x => x - p) '' (range k ∩ U), marked K = ∅ ∧
      ∃ w : Window K, Nonempty (Coordinates w) ∧ ∀ O ∈ 𝓝 (0:E), ∃ V ⊆ O, IsOpen V ∧ 0 ∈ V ∧ V ∩ L ⊆ K ∧
        ∃ (P : Patch w L V) (r : ℝ), P.BallData r ∧ ball 0 r ⊆ V := by
  intro L
  rcases h.wild_patch_coords hd hk hL hp hu with inf | ⟨K,sub,hm,w,c,hw⟩
  · exact .inl inf
  refine .inr ⟨K,sub,hm,w,c,?_⟩
  intro O ho
  obtain ⟨V,hV,op,h0,loc,⟨P⟩⟩ := hw O ho
  obtain ⟨r,hr⟩ := P.ball_data
  exact ⟨V,hV,op,h0,loc,P,r,hr,
    (hr.fills P.mapPoint P.cont (fun _ _ => rfl)).trans (image_subset_iff.mpr P.maps)⟩

theorem Face.DiskTheorem.wild_family {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Face.DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) (hL : IsClosed (range k))
    {p : E} (hp : p ∈ wildSet (range k)) {U : Set E} (hu : U ∈ 𝓝 p) :
    let L := (fun x => x - p) '' (range k)
    (marked (range k ∩ U)).Infinite ∨
    ∃ K ⊆ (fun x => x - p) '' (range k ∩ U), marked K = ∅ ∧
      ∃ w : Window K, ∀ O ∈ 𝓝 (0:E), ∃ V ⊆ O, IsOpen V ∧ 0 ∈ V ∧ V ∩ L ⊆ K ∧
        ∃ (P : Patch w L V) (r : ℝ), P.BallData r ∧ ball 0 r ⊆ V := by
  intro L
  rcases h.wild_family_coords hd hk hL hp hu with inf | ⟨K,sub,hm,w,_,hw⟩
  · exact .inl inf
  exact .inr ⟨K,sub,hm,w,hw⟩

end Quadrisecants

