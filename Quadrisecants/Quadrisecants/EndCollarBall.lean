import Quadrisecants.EndCollarFlat

/-!
# Choosing a closed ball in a straightening chart

The source uses the maximum norm on the product of the plane and the
line. A smaller closed ball leaves room for a chart on both sides of
every boundary point. Its only intersections with the arc on the rim
are the poles of the straight diameter.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K U : Set Y} {y : Y}

structure CutBall (K : Set Y) where
  e : OpenPartialHomeomorph (ℂ × ℝ) Y
  r : ℝ
  pos : 0 < r
  src : closedBall 0 r ⊆ e.source
  straight : ∀ q ∈ closedBall 0 r, ∀ᶠ z in 𝓝 q, e z ∈ K ↔ z.1 = 0

namespace CutBall

variable (B : CutBall K)

def center := B.e 0
def solid := B.e '' closedBall 0 B.r
def hole := B.e '' ball 0 B.r
def rim := B.e '' sphere 0 B.r

theorem compact : IsCompact B.solid :=
  (isCompact_closedBall _ _).image_of_continuousOn (B.e.continuousOn.mono B.src)

theorem isOpen : IsOpen B.hole :=
  (B.e.isOpen_image_iff_of_subset_source (ball_subset_closedBall.trans B.src)).mpr isOpen_ball

theorem center_mem : B.center ∈ B.hole := mem_image_of_mem _ (mem_ball_self B.pos)

theorem hole_subset : B.hole ⊆ B.solid := image_mono ball_subset_closedBall

theorem rim_subset : B.rim ⊆ B.solid := image_mono sphere_subset_closedBall

theorem mem_hole {x : ℂ × ℝ} (hx : x ∈ B.e.source) :
    B.e x ∈ B.hole ↔ x ∈ ball 0 B.r := by
  refine ⟨?_,mem_image_of_mem _⟩
  rintro ⟨q,hq,eq⟩
  exact B.e.injOn (B.src (ball_subset_closedBall hq)) hx eq ▸ hq

theorem rim_eq : B.rim = B.solid \ B.hole := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨mem_image_of_mem _ (sphere_subset_closedBall hx),?_⟩
    exact fun h => (mem_sphere.mp hx).not_lt
      (mem_ball.mp ((B.mem_hole (B.src (sphere_subset_closedBall hx))).mp h))
  · rintro ⟨⟨x,hx,rfl⟩,miss⟩
    exact ⟨x,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx) (not_lt.mp
      fun h => miss (mem_image_of_mem _ (mem_ball.mpr h)))),rfl⟩

theorem pole {z : Y} (hz : z ∈ B.rim) (hk : z ∈ K) :
    ∃ t : ℝ, |t| = B.r ∧ B.e (0,t) = z := by
  obtain ⟨⟨w,t⟩,h,rfl⟩ := hz
  have hw : w = 0 := (B.straight _ (sphere_subset_closedBall h)).self_of_nhds.mp hk
  subst w
  refine ⟨t,?_,rfl⟩
  simpa [mem_sphere,Prod.dist_eq,Real.dist_eq] using h

end CutBall

theorem NormalChart.cutBall (h : NormalChart Kᶜ y univ) (near : U ∈ 𝓝 y) :
    ∃ B : CutBall K, B.center = y ∧ B.solid ⊆ U := by
  obtain ⟨e,src,rfl,rule⟩ := h
  have line : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), e q ∈ K ↔ q.1 = 0 := by
    filter_upwards [rule] with q hq
    simpa using not_congr hq
  have ns := e.open_source.mem_nhds src
  have near' := (e.continuousAt src).preimage_mem_nhds near
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ns (inter_mem near' (eventually_eventually_nhds.mpr line)))
  let B : CutBall K := ⟨e,r,hr,fun _ hx => (s hx).1,fun _ hx => (s hx).2.2⟩
  exact ⟨B,rfl,image_subset_iff.mpr (fun _ hx => (s hx).2.1)⟩

theorem NormalChart.embed {X : Type*} [MetricSpace X] {T : Set X} {x : X}
    (h : NormalChart Tᶜ x univ) {j : X → Y} (emb : IsOpenEmbedding j) :
    NormalChart (j '' T)ᶜ (j x) univ := by
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨e,src,rfl,rule⟩ := h
  let f := e.trans (emb.toOpenPartialHomeomorph j)
  refine ⟨f,⟨src,trivial⟩,rfl,?_⟩
  filter_upwards [rule] with q hq
  change j (e q) ∉ j '' T ↔ _
  rw [emb.injective.mem_set_image]
  exact hq

end
end Quadrisecants.EndCollar
